//! Stage dependency graph with strict host/model boundary enforcement.
//!
//! Ported from `experiments/nvidia/omega_engine/stage_graph.py`.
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

pub fn validate_stage_graph(stages: &[Stage]) -> Result<(), StageGraphRefusal> {
    if stages.is_empty() {
        return Err(StageGraphRefusal::EmptyStages);
    }
    let mut ids = BTreeSet::new();
    for s in stages {
        if s.id.trim().is_empty() {
            return Err(StageGraphRefusal::EmptyField("stage.id"));
        }
        if !ids.insert(s.id.as_str()) {
            return Err(StageGraphRefusal::DuplicateStage(s.id.clone()));
        }
        let mut req_seen = BTreeSet::new();
        for r in &s.requires {
            if r.trim().is_empty() {
                return Err(StageGraphRefusal::EmptyField("stage.requires"));
            }
            if !req_seen.insert(r.as_str()) {
                return Err(StageGraphRefusal::DuplicateDependency(s.id.clone()));
            }
        }
        match s.executor {
            Executor::Host => {
                if s.seat.is_some() || s.model.is_some() {
                    return Err(StageGraphRefusal::ModelOnHostStage(s.id.clone()));
                }
                if s.handler.as_deref().is_none_or(|h| h.trim().is_empty()) {
                    return Err(StageGraphRefusal::MissingHandler(s.id.clone()));
                }
            }
            Executor::Model => {
                if s.handler.is_some() {
                    return Err(StageGraphRefusal::HandlerOnModelStage(s.id.clone()));
                }
                if s.seat.as_deref().is_none_or(|seat| seat.trim().is_empty()) {
                    return Err(StageGraphRefusal::MissingSeat(s.id.clone()));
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

/// Execute stages strictly in topological order; every `requires` must complete first.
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

/// Canonical 6-stage White Barn graph: every model seat is bracketed by host code.
pub fn default_white_barn_graph() -> Vec<Stage> {
    vec![
        Stage::host("barn", "Stage 1: The Barn", "barn_admit", &[]),
        Stage::host(
            "entryway",
            "Stage 2: Entryway (Hella/Helel)",
            "entryway_geometry",
            &["barn"],
        ),
        Stage::model(
            "begemot",
            "Stage 3a: Forge Constructor",
            "constructor",
            &["entryway"],
        ),
        Stage::host(
            "host_check",
            "Stage 3b: Host Verification",
            "host_checker",
            &["begemot"],
        ),
        Stage::model(
            "koroviev_a",
            "Stage 3c: Blind Opposer A",
            "opposer",
            &["host_check"],
        ),
        Stage::model(
            "koroviev_b",
            "Stage 3d: Blind Opposer B",
            "opposer",
            &["host_check"],
        ),
        Stage::host(
            "host_replay",
            "Stage 3e: Host Witness Replay",
            "host_witness_replay",
            &["koroviev_a", "koroviev_b"],
        ),
        Stage::model(
            "woland",
            "Stage 3f: Advisory Adjudicator",
            "adjudicator",
            &["host_replay"],
        ),
        Stage::host("sieve", "Stage 4: Sieve & Gate", "sieve_gate", &["woland"]),
        Stage::model(
            "consolidator",
            "Stage 5a: State Consolidator",
            "consolidator",
            &["sieve"],
        ),
        Stage::host(
            "gardens",
            "Stage 5b: Gardens Custody & Replacement",
            "gardens_route",
            &["consolidator"],
        ),
        Stage::host(
            "immune",
            "Stage 6: Trace DAG & Antibody Miner",
            "mine_antibodies",
            &["gardens"],
        ),
    ]
}
