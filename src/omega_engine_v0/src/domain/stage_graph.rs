//! Stage dependency graph with strict host/model boundary enforcement.
//!
//! Ported from `experiments/nvidia/omega_engine/stage_graph.py`; the
//! Python module remains the owner for the Python shell during
//! migration, this module for `_v0` consumers. Retirement of the
//! duplicate is owed when the shell thins; no single-owner claim is made.
//! Host stages are code: assigning a seat or model to a host stage is a typed
//! refusal (`MODEL_ON_HOST_STAGE`). Execution enforces topological order.

use std::collections::BTreeSet;
use std::fmt;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Executor {
    Model,
    Host,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Stage {
    pub id: String,
    pub name: String,
    pub executor: Executor,
    pub requires: Vec<String>,
    pub seat: Option<String>,
    pub model: Option<String>,
    pub handler: Option<String>,
}

impl Stage {
    pub fn host(
        id: impl Into<String>,
        name: impl Into<String>,
        handler: impl Into<String>,
        requires: &[&str],
    ) -> Self {
        Self {
            id: id.into(),
            name: name.into(),
            executor: Executor::Host,
            requires: requires.iter().map(|s| (*s).to_string()).collect(),
            seat: None,
            model: None,
            handler: Some(handler.into()),
        }
    }

    pub fn model(
        id: impl Into<String>,
        name: impl Into<String>,
        seat: impl Into<String>,
        requires: &[&str],
    ) -> Self {
        Self {
            id: id.into(),
            name: name.into(),
            executor: Executor::Model,
            requires: requires.iter().map(|s| (*s).to_string()).collect(),
            seat: Some(seat.into()),
            model: None,
            handler: None,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StageGraphRefusal {
    EmptyStages,
    EmptyField(&'static str),
    DuplicateStage(String),
    ModelOnHostStage(String),
    HandlerOnModelStage(String),
    MissingSeat(String),
    MissingHandler(String),
    DuplicateDependency(String),
    MissingDependency { stage: String, missing: String },
    StageCycle(String),
    StageHandlerFailed { stage: String, detail: String },
}

impl StageGraphRefusal {
    pub fn code(&self) -> &'static str {
        match self {
            StageGraphRefusal::EmptyStages => "STAGE_GRAPH_SHAPE",
            StageGraphRefusal::EmptyField(_) => "EMPTY_FIELD",
            StageGraphRefusal::DuplicateStage(_) => "DUPLICATE_STAGE",
            StageGraphRefusal::ModelOnHostStage(_) => "MODEL_ON_HOST_STAGE",
            StageGraphRefusal::HandlerOnModelStage(_) => "HANDLER_ON_MODEL_STAGE",
            StageGraphRefusal::MissingSeat(_) => "MISSING_SEAT",
            StageGraphRefusal::MissingHandler(_) => "MISSING_HANDLER",
            StageGraphRefusal::DuplicateDependency(_) => "DUPLICATE_DEPENDENCY",
            StageGraphRefusal::MissingDependency { .. } => "MISSING_DEPENDENCY",
            StageGraphRefusal::StageCycle(_) => "STAGE_CYCLE",
            StageGraphRefusal::StageHandlerFailed { .. } => "STAGE_HANDLER",
        }
    }
}

impl fmt::Display for StageGraphRefusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}: {:?}", self.code(), self)
    }
}

fn check_canonical(value: &str, field: &'static str) -> Result<(), StageGraphRefusal> {
    // Canonical identifiers: nonempty, no surrounding whitespace, so
    // whitespace variants cannot alias as distinct stages/seats.
    if value.trim().is_empty() || value.trim() != value {
        return Err(StageGraphRefusal::EmptyField(field));
    }
    Ok(())
}

/// Structural validation: identifiers, executor/seat/handler shape, and
/// dependency existence. Cycle freedom is established by `topo_order`
/// (which `execute_stage_graph` uses), not by this function alone.
pub fn validate_stage_graph(stages: &[Stage]) -> Result<(), StageGraphRefusal> {
    if stages.is_empty() {
        return Err(StageGraphRefusal::EmptyStages);
    }
    let mut ids = BTreeSet::new();
    for s in stages {
        check_canonical(&s.id, "stage.id")?;
        if s.name.trim().is_empty() {
            return Err(StageGraphRefusal::EmptyField("stage.name"));
        }
        if !ids.insert(s.id.as_str()) {
            return Err(StageGraphRefusal::DuplicateStage(s.id.clone()));
        }
        let mut req_seen = BTreeSet::new();
        for r in &s.requires {
            check_canonical(r, "stage.requires")?;
            if !req_seen.insert(r.as_str()) {
                return Err(StageGraphRefusal::DuplicateDependency(s.id.clone()));
            }
        }
        match s.executor {
            Executor::Host => {
                if s.seat.is_some() || s.model.is_some() {
                    return Err(StageGraphRefusal::ModelOnHostStage(s.id.clone()));
                }
                match s.handler.as_deref() {
                    None => return Err(StageGraphRefusal::MissingHandler(s.id.clone())),
                    Some(h) => check_canonical(h, "stage.handler")?,
                }
            }
            Executor::Model => {
                if s.handler.is_some() {
                    return Err(StageGraphRefusal::HandlerOnModelStage(s.id.clone()));
                }
                match s.seat.as_deref() {
                    None => return Err(StageGraphRefusal::MissingSeat(s.id.clone())),
                    Some(seat) => check_canonical(seat, "stage.seat")?,
                }
                if let Some(model) = s.model.as_deref() {
                    check_canonical(model, "stage.model")?;
                }
            }
        }
    }
    for s in stages {
        for r in &s.requires {
            if r == &s.id {
                return Err(StageGraphRefusal::StageCycle(s.id.clone()));
            }
            if !ids.contains(r.as_str()) {
                return Err(StageGraphRefusal::MissingDependency {
                    stage: s.id.clone(),
                    missing: r.clone(),
                });
            }
        }
    }
    Ok(())
}

/// Stable topological sort (preserves input order among ready stages).
pub fn topo_order(stages: &[Stage]) -> Result<Vec<Stage>, StageGraphRefusal> {
    validate_stage_graph(stages)?;
    let mut done_ids = BTreeSet::new();
    let mut remaining: Vec<usize> = (0..stages.len()).collect();
    let mut ordered = Vec::with_capacity(stages.len());

    while !remaining.is_empty() {
        let ready_pos = remaining.iter().position(|&idx| {
            stages[idx]
                .requires
                .iter()
                .all(|req| done_ids.contains(req.as_str()))
        });
        let Some(pos) = ready_pos else {
            let cycle_ids: Vec<&str> = remaining.iter().map(|&i| stages[i].id.as_str()).collect();
            return Err(StageGraphRefusal::StageCycle(cycle_ids.join(",")));
        };
        let idx = remaining.remove(pos);
        done_ids.insert(stages[idx].id.as_str());
        ordered.push(stages[idx].clone());
    }
    Ok(ordered)
}

/// Execute stages strictly in topological order; every `requires` must
/// complete first. Callback contract: `dispatch` is called once per
/// stage in topological order; the first `Err` stops execution (later
/// stages are not dispatched) and is reported as `StageHandlerFailed`
/// naming the stage. A panic in `dispatch` propagates to the caller;
/// stages already dispatched are not rolled back.
pub fn execute_stage_graph<F>(
    stages: &[Stage],
    mut dispatch: F,
) -> Result<Vec<String>, StageGraphRefusal>
where
    F: FnMut(&Stage) -> Result<(), String>,
{
    let ordered = topo_order(stages)?;
    let mut done = Vec::with_capacity(ordered.len());
    for stage in &ordered {
        dispatch(stage).map_err(|detail| StageGraphRefusal::StageHandlerFailed {
            stage: stage.id.clone(),
            detail,
        })?;
        done.push(stage.id.clone());
    }
    Ok(done)
}

/// Canonical White Barn graph in house order: Hella receives the prompt
/// first and routes it, Begemot constructs, Koroviev opposes, Woland
/// adjudicates, and only Woland's route sends a result to the Master.
/// Every model seat is an employee, bracketed by host code.
pub fn default_white_barn_graph() -> Vec<Stage> {
    vec![
        Stage::host(
            "barn",
            "Stage 1: The Barn (host admission)",
            "barn_admit",
            &[],
        ),
        Stage::model(
            "hella",
            "Stage 2: Entryway — Hella receives the prompt, Prompt Geometry, work/ignore routing",
            "hella",
            &["barn"],
        ),
        Stage::model(
            "begemot",
            "Stage 3a: Forge — Begemot constructs three similar candidates",
            "begemot",
            &["hella"],
        ),
        Stage::host(
            "host_check",
            "Stage 3b: Host Verification",
            "host_checker",
            &["begemot"],
        ),
        Stage::model(
            "koroviev",
            "Stage 3c: Forge — Koroviev opposes each candidate in detail",
            "koroviev",
            &["host_check"],
        ),
        Stage::host(
            "host_replay",
            "Stage 3d: Host Witness Replay",
            "host_witness_replay",
            &["koroviev"],
        ),
        Stage::model(
            "woland",
            "Stage 3e: Forge — Woland adjudicates and routes",
            "woland",
            &["host_replay"],
        ),
        Stage::host("sieve", "Stage 4: Sieve & Gate", "sieve_gate", &["woland"]),
        Stage::model(
            "the_master",
            "Stage 5a: The Master — formal review (Lean/Python) when Woland routes there",
            "the_master",
            &["sieve"],
        ),
        Stage::host(
            "gardens",
            "Stage 5b: Gardens Custody & Replacement",
            "gardens_route",
            &["the_master"],
        ),
        Stage::host(
            "immune",
            "Stage 6: Trace, Narrative & Antibody/Operad Mining",
            "mine_antibodies",
            &["gardens"],
        ),
    ]
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn whitespace_variant_stage_ids_refused() {
        let stages = vec![
            Stage::host(" barn", "x", "h", &[]),
            Stage::host("barn", "y", "h", &[]),
        ];
        assert!(topo_order(&stages).is_err());
        let stages = vec![Stage::host("barn", "  ", "h", &[])];
        assert_eq!(
            validate_stage_graph(&stages).unwrap_err().code(),
            "EMPTY_FIELD"
        );
    }

    #[test]
    fn topo_order_is_deterministic_and_respects_dependencies() {
        let stages = vec![
            Stage::host("c", "c", "h", &["a", "b"]),
            Stage::host("b", "b", "h", &[]),
            Stage::host("a", "a", "h", &[]),
        ];
        let ids: Vec<String> = topo_order(&stages)
            .unwrap()
            .into_iter()
            .map(|s| s.id)
            .collect();
        // Ready stages keep input order: b before a, then c.
        assert_eq!(ids, vec!["b", "a", "c"]);
        let again: Vec<String> = topo_order(&stages)
            .unwrap()
            .into_iter()
            .map(|s| s.id)
            .collect();
        assert_eq!(ids, again);
    }

    #[test]
    fn execute_stops_at_first_handler_failure() {
        let stages = default_white_barn_graph();
        let mut dispatched: Vec<String> = Vec::new();
        let err = execute_stage_graph(&stages, |stage| {
            dispatched.push(stage.id.clone());
            if stage.id == "host_check" {
                Err("boom".to_string())
            } else {
                Ok(())
            }
        })
        .unwrap_err();
        assert_eq!(err.code(), "STAGE_HANDLER");
        assert_eq!(dispatched.last().map(String::as_str), Some("host_check"));
        assert!(!dispatched.iter().any(|id| id == "sieve"));
    }

    #[test]
    fn empty_duplicate_and_self_dependency_refused() {
        assert_eq!(
            validate_stage_graph(&[]).unwrap_err().code(),
            "STAGE_GRAPH_SHAPE"
        );
        let dup = vec![
            Stage::host("a", "a", "h", &[]),
            Stage::host("a", "a2", "h", &[]),
        ];
        assert_eq!(
            validate_stage_graph(&dup).unwrap_err().code(),
            "DUPLICATE_STAGE"
        );
        let self_dep = vec![Stage::host("a", "a", "h", &["a"])];
        assert_eq!(
            validate_stage_graph(&self_dep).unwrap_err().code(),
            "STAGE_CYCLE"
        );
    }

    #[test]
    fn diamond_executes_each_stage_once() {
        let stages = vec![
            Stage::host("d", "d", "h", &["b", "c"]),
            Stage::host("b", "b", "h", &["a"]),
            Stage::host("c", "c", "h", &["a"]),
            Stage::host("a", "a", "h", &[]),
        ];
        let mut dispatched: Vec<String> = Vec::new();
        let done = execute_stage_graph(&stages, |s| {
            dispatched.push(s.id.clone());
            Ok(())
        })
        .unwrap();
        assert_eq!(done.len(), 4);
        dispatched.sort();
        assert_eq!(dispatched, vec!["a", "b", "c", "d"]);
    }

    #[test]
    fn cycle_and_missing_dependency_are_distinct_refusals() {
        let cyc = vec![
            Stage::host("a", "a", "h", &["b"]),
            Stage::host("b", "b", "h", &["a"]),
        ];
        assert_eq!(topo_order(&cyc).unwrap_err().code(), "STAGE_CYCLE");
        let missing = vec![Stage::host("a", "a", "h", &["ghost"])];
        assert_eq!(
            validate_stage_graph(&missing).unwrap_err().code(),
            "MISSING_DEPENDENCY"
        );
    }
}
