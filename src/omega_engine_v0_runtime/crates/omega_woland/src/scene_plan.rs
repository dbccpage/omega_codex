//! Declared scene plans: the order of a run as finite data that the host walks.
//!
//! A plan is an existing `omega.oeas.scene-graph.v1` graph, an existing `StopCondition`,
//! an optional goal card (the research loop's `Mission`) and a parallelism bound. The host
//! walks it with the same transition rule as `DeterministicScheduler`
//! (`stage::scheduler::select_transition`), so a back-edge ("back to Pilate") is an ordinary
//! declared transition into an earlier scene, and every revisit counts against that scene's
//! `max_visits`. Time is tape order only; nothing here reads a clock.
//!
//! `know_owe` replaces "are you done?" with two lists computed from host facts: the goal's
//! done predicates that a host check discharged, with evidence, and everything still owed.
//! It returns the highest verified terminal the facts allow; the routing host still decides
//! the disposition.
//!
//! Version 1 refuses `max_parallel != 1`: fork/join under LGGR is a later slice.
//! Seat replies, proposed next scenes and plans themselves carry `AuthorityEffect: None`.
use crate::research_loop::canonical;
use crate::research_loop::mission::{AdmittedMission, Mission};
use crate::research_loop::routing::Disposition;
use crate::research_loop::state::{CheckStatus, HostCheck};
use crate::stage::ports::Refusal;
use crate::stage::run::StopCondition;
use crate::stage::scheduler::select_transition;
use crate::stage::topology::{SceneGraph, SceneSpec, RESULT_STATUSES};
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet, VecDeque};

pub const SCENE_PLAN_SCHEMA: &str = "omega.woland.scene-plan.v1";
pub const SCENE_WALK_SCHEMA: &str = "omega.woland.scene-walk.v1";
pub const KNOW_OWE_SCHEMA: &str = "omega.woland.know-owe.v1";

/// The teamwork v4 role order and its repair loop, as data shared with Python.
pub const TEAMWORK_RETINUE_ORDER_V1: &str = include_str!(
    "../../../../omega_engine_woland/the_master_and_margarita/scene_plans/teamwork_retinue_order_v1.json"
);

const LOCUS: &str = "omega_woland.scene_plan";
const MAX_TAPE_STEPS: usize = 4096;

fn refuse(code: &str, message: impl Into<String>) -> Refusal {
    let mut refusal = Refusal::new(code, message);
    refusal.locus = LOCUS.into();
    refusal
}

fn invalid(message: impl Into<String>) -> Refusal {
    refuse("SCENE_PLAN_INVALID", message)
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ScenePlan {
    pub schema_version: String,
    pub plan_id: String,
    #[serde(default)]
    pub description: String,
    pub graph: SceneGraph,
    pub stop: StopCondition,
    /// The goal card. Absent means the run has no declared done predicates.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub mission: Option<Mission>,
    pub max_parallel: u32,
    pub authority_effect: String,
}

/// A plan that passed admission. `step_bound` is the declared finite bound on scene steps;
/// `dead_transition_ids` are edges that can never fire (every trigger status is either not
/// allowed at the source scene or a stop status). They are reported, not refused, because
/// the shipped council layout has one.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AdmittedScenePlan {
    pub plan: ScenePlan,
    pub plan_sha256: String,
    pub mission_sha256: Option<String>,
    pub step_bound: u32,
    pub dead_transition_ids: Vec<String>,
}

fn plan_id_ok(id: &str) -> bool {
    !id.is_empty()
        && id.len() <= 128
        && id
            .bytes()
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'_' || b == b'-')
}

fn scene<'a>(graph: &'a SceneGraph, scene_id: &str) -> Option<&'a SceneSpec> {
    graph.scenes.iter().find(|s| s.scene_id == scene_id)
}

fn reachable(graph: &SceneGraph) -> BTreeSet<String> {
    let mut seen = BTreeSet::from([graph.entry_scene_id.clone()]);
    let mut queue = VecDeque::from([graph.entry_scene_id.clone()]);
    while let Some(current) = queue.pop_front() {
        for edge in graph
            .transitions
            .iter()
            .filter(|e| e.source_scene_id == current)
        {
            if seen.insert(edge.target_scene_id.clone()) {
                queue.push_back(edge.target_scene_id.clone());
            }
        }
    }
    seen
}

fn dead_transitions(graph: &SceneGraph, stop: &StopCondition) -> Vec<String> {
    graph
        .transitions
        .iter()
        .filter(|edge| {
            let allowed = scene(graph, &edge.source_scene_id)
                .map(|s| s.allowed_result_statuses.clone())
                .unwrap_or_default();
            !edge
                .trigger_statuses
                .iter()
                .any(|status| allowed.contains(status) && !stop.stop_on_statuses.contains(status))
        })
        .map(|edge| edge.transition_id.clone())
        .collect()
}

impl ScenePlan {
    fn check_envelope(&self) -> Result<(), Refusal> {
        if self.schema_version != SCENE_PLAN_SCHEMA {
            return Err(invalid(format!(
                "schema_version must be {SCENE_PLAN_SCHEMA}"
            )));
        }
        if self.authority_effect != "None" {
            return Err(invalid("authority_effect must be None"));
        }
        if !plan_id_ok(&self.plan_id) {
            return Err(invalid("plan_id is 1..128 bytes of [a-z0-9_-]"));
        }
        if self.description.len() > 4096 {
            return Err(invalid("description exceeds 4096 bytes"));
        }
        if self.max_parallel != 1 {
            return Err(refuse(
                "SCENE_PLAN_PARALLEL_UNSUPPORTED",
                "scene-plan.v1 runs one scene at a time; fork/join under LGGR is not implemented",
            ));
        }
        Ok(())
    }

    fn check_reachability(&self) -> Result<(), Refusal> {
        let seen = reachable(&self.graph);
        if let Some(lost) = self
            .graph
            .scenes
            .iter()
            .find(|s| !seen.contains(&s.scene_id))
        {
            return Err(refuse(
                "SCENE_PLAN_UNREACHABLE_SCENE",
                format!(
                    "scene {} is not reachable from the entry scene",
                    lost.scene_id
                ),
            ));
        }
        if !self.graph.scenes.iter().any(|s| s.terminal) {
            return Err(refuse(
                "SCENE_PLAN_NO_TERMINAL",
                "no terminal scene is reachable",
            ));
        }
        Ok(())
    }

    fn step_bound(&self) -> u32 {
        let visits: u64 = self
            .graph
            .scenes
            .iter()
            .map(|s| u64::from(s.max_visits))
            .sum();
        let visits = u32::try_from(visits).unwrap_or(u32::MAX);
        visits
            .min(self.stop.max_scene_steps)
            .min(self.stop.max_total_budget)
    }

    pub fn admit(raw: &Value) -> Result<AdmittedScenePlan, Refusal> {
        let plan: ScenePlan =
            serde_json::from_value(raw.clone()).map_err(|e| invalid(e.to_string()))?;
        plan.check_envelope()?;
        plan.check_reachability()?;
        let mission_sha256 = match &plan.mission {
            Some(mission) => {
                let raw = serde_json::to_value(mission).map_err(|e| invalid(e.to_string()))?;
                Some(AdmittedMission::admit(&raw)?.mission_sha256)
            }
            None => None,
        };
        let value = serde_json::to_value(&plan).map_err(|e| invalid(e.to_string()))?;
        Ok(AdmittedScenePlan {
            plan_sha256: canonical::digest(&value)?,
            step_bound: plan.step_bound(),
            dead_transition_ids: dead_transitions(&plan.graph, &plan.stop),
            mission_sha256,
            plan,
        })
    }

    /// The seven-act council order as a plan: the council's own graph and stop condition.
    pub fn from_council(
        assembly: &crate::council::CouncilAssembly,
    ) -> Result<AdmittedScenePlan, Refusal> {
        let raw = json!({
            "schema_version": SCENE_PLAN_SCHEMA,
            "plan_id": "seven_act_council_v1",
            "description": "The council_layout_v1.json acts and transitions with the council stop condition.",
            "graph": serde_json::to_value(&assembly.graph).map_err(|e| invalid(e.to_string()))?,
            "stop": serde_json::to_value(&assembly.stop).map_err(|e| invalid(e.to_string()))?,
            "max_parallel": 1,
            "authority_effect": "None",
        });
        Self::admit(&raw)
    }

    /// The teamwork v4 role order and repair loop shipped as data.
    pub fn teamwork_retinue_order() -> Result<AdmittedScenePlan, Refusal> {
        let raw: Value =
            serde_json::from_str(TEAMWORK_RETINUE_ORDER_V1).map_err(|e| invalid(e.to_string()))?;
        Self::admit(&raw)
    }
}

/// One observed scene result on a run tape.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SceneStep {
    pub scene_id: String,
    pub status: String,
    #[serde(default)]
    pub residual_codes: Vec<String>,
    /// The scheduler's progress measure; a run of steps without progress ends in HOLD.
    #[serde(default = "progressed_default")]
    pub progressed: bool,
}

fn progressed_default() -> bool {
    true
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SceneMove {
    pub index: usize,
    pub scene_id: String,
    pub status: String,
    pub transition_id: Option<String>,
    pub next_scene_id: Option<String>,
    pub terminal_status: String,
}

/// The host's reading of a tape against a plan. `RUNNING` with `current_scene_id` means
/// the plan expects that scene next.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SceneWalk {
    pub schema_version: String,
    pub plan_id: String,
    pub plan_sha256: String,
    pub moves: Vec<SceneMove>,
    pub visits: BTreeMap<String, u32>,
    pub steps: u32,
    pub current_scene_id: String,
    pub terminal_status: String,
    pub authority_effect: String,
}

struct Cursor<'a> {
    plan: &'a ScenePlan,
    current: String,
    visits: BTreeMap<String, u32>,
    steps: u32,
    remaining: u32,
    dry: u32,
    terminal: String,
}

impl<'a> Cursor<'a> {
    fn new(plan: &'a ScenePlan) -> Self {
        let entry = plan.graph.entry_scene_id.clone();
        Self {
            plan,
            visits: BTreeMap::from([(entry.clone(), 1)]),
            current: entry,
            steps: 0,
            remaining: plan.stop.max_total_budget,
            dry: 0,
            terminal: "RUNNING".into(),
        }
    }

    fn check_step(&self, index: usize, step: &SceneStep) -> Result<&'a SceneSpec, Refusal> {
        if self.terminal != "RUNNING" {
            return Err(refuse(
                "SCENE_PLAN_TAPE_PAST_TERMINAL",
                format!("step {index} follows terminal status {}", self.terminal),
            ));
        }
        if step.scene_id != self.current {
            return Err(refuse(
                "SCENE_PLAN_TAPE_DIVERGED",
                format!(
                    "step {index} reports scene {} where the plan routes to {}",
                    step.scene_id, self.current
                ),
            ));
        }
        let spec = scene(&self.plan.graph, &self.current)
            .ok_or_else(|| invalid("current scene is absent from the plan"))?;
        if !RESULT_STATUSES.contains(&step.status.as_str())
            || !spec.allowed_result_statuses.contains(&step.status)
        {
            return Err(refuse(
                "SCENE_PLAN_STATUS_NOT_ALLOWED",
                format!(
                    "step {index}: scene {} does not allow {}",
                    spec.scene_id, step.status
                ),
            ));
        }
        if step
            .residual_codes
            .iter()
            .any(|c| c.trim().is_empty() || c.len() > 128)
        {
            return Err(invalid(format!(
                "step {index}: residual codes must be nonblank"
            )));
        }
        Ok(spec)
    }

    /// Mirrors `DeterministicScheduler::advance_state`, in the same order.
    fn advance(&mut self, index: usize, step: &SceneStep) -> Result<SceneMove, Refusal> {
        let spec = self.check_step(index, step)?;
        self.steps += 1;
        self.remaining = self.remaining.saturating_sub(1);
        self.dry = if step.progressed { 0 } else { self.dry + 1 };
        let stop = &self.plan.stop;
        let mut transition_id = None;
        let mut next = None;
        if stop.stop_on_statuses.contains(&step.status) {
            self.terminal = step.status.clone();
        } else if spec.terminal {
            self.terminal = "COMPLETED".into();
        } else if self.steps >= stop.max_scene_steps || self.remaining == 0 {
            self.terminal = "EXHAUSTED".into();
        } else if self.dry >= stop.max_dry_rounds {
            self.terminal = "HOLD".into();
        } else if let Some(edge) = select_transition(
            &self.plan.graph,
            &self.current,
            &step.status,
            &step.residual_codes,
        ) {
            transition_id = Some(edge.transition_id.clone());
            next = Some(edge.target_scene_id.clone());
        } else {
            self.terminal = "HOLD".into();
        }
        if let Some(target) = &next {
            let spec = scene(&self.plan.graph, target)
                .ok_or_else(|| invalid("transition target is absent from the plan"))?;
            let count = self.visits.entry(target.clone()).or_insert(0);
            *count += 1;
            if *count > spec.max_visits {
                // As the scheduler does: the overflowing visit is counted, capped at 64.
                *count = (*count).min(64);
                self.terminal = "HOLD".into();
                next = None;
            } else {
                self.current = target.clone();
            }
        }
        Ok(SceneMove {
            index,
            scene_id: step.scene_id.clone(),
            status: step.status.clone(),
            transition_id,
            next_scene_id: next,
            terminal_status: self.terminal.clone(),
        })
    }
}

/// Walk a tape of observed scene results through an admitted plan.
pub fn walk(admitted: &AdmittedScenePlan, steps: &[SceneStep]) -> Result<SceneWalk, Refusal> {
    if steps.len() > MAX_TAPE_STEPS {
        return Err(invalid(format!(
            "a tape holds at most {MAX_TAPE_STEPS} steps"
        )));
    }
    let mut cursor = Cursor::new(&admitted.plan);
    let mut moves = Vec::with_capacity(steps.len());
    for (index, step) in steps.iter().enumerate() {
        moves.push(cursor.advance(index, step)?);
    }
    Ok(SceneWalk {
        schema_version: SCENE_WALK_SCHEMA.into(),
        plan_id: admitted.plan.plan_id.clone(),
        plan_sha256: admitted.plan_sha256.clone(),
        moves,
        visits: cursor.visits,
        steps: cursor.steps,
        current_scene_id: cursor.current,
        terminal_status: cursor.terminal,
        authority_effect: "None".into(),
    })
}

/// Host facts for the Know/Owe ledger. Every list is host-produced; model text never
/// enters here except as an identifier of an open finding.
#[derive(Debug, Clone, PartialEq, Eq, Default, Serialize, Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct KnowOweInput {
    pub host_checks: Vec<HostCheck>,
    pub residual_claim_ids: Vec<String>,
    pub open_findings: Vec<String>,
    pub missing_roles: Vec<String>,
    pub not_measured: Vec<String>,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct Known {
    pub check_id: String,
    pub evidence_refs: Vec<String>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(rename_all = "SCREAMING_SNAKE_CASE")]
pub enum OweKind {
    UndischargedPredicate,
    FailedPredicate,
    PassWithoutEvidence,
    RequiredClaimResidual,
    UndeclaredClaimResidual,
    OptionalClaimResidual,
    OpenFinding,
    MissingRole,
    NotMeasured,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct Owed {
    pub kind: OweKind,
    pub id: String,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct KnowOwe {
    pub schema_version: String,
    pub mission_id: String,
    pub know: Vec<Known>,
    pub owe: Vec<Owed>,
    /// Host checks that discharge no done predicate. Listed, never counted.
    pub extra_check_ids: Vec<String>,
    /// The highest verified terminal these facts allow; `None` allows no verified terminal.
    pub verified_ceiling: Option<Disposition>,
    pub authority_effect: String,
}

fn distinct_ids(name: &str, values: &[String]) -> Result<BTreeSet<String>, Refusal> {
    let mut seen = BTreeSet::new();
    for value in values {
        if value.trim().is_empty() || !seen.insert(value.clone()) {
            return Err(refuse(
                "KNOW_OWE_INPUT_INVALID",
                format!("{name} entries must be nonblank and distinct"),
            ));
        }
    }
    Ok(seen)
}

fn predicate_ledger(
    mission: &Mission,
    checks: &BTreeMap<&str, &HostCheck>,
    know: &mut Vec<Known>,
    owe: &mut Vec<Owed>,
) {
    for predicate in &mission.done_predicates {
        let kind = match checks.get(predicate.as_str()) {
            Some(check) if check.status == CheckStatus::Pass && !check.evidence_refs.is_empty() => {
                know.push(Known {
                    check_id: predicate.clone(),
                    evidence_refs: check.evidence_refs.clone(),
                });
                continue;
            }
            Some(check) if check.status == CheckStatus::Pass => OweKind::PassWithoutEvidence,
            Some(check) if check.status == CheckStatus::Fail => OweKind::FailedPredicate,
            _ => OweKind::UndischargedPredicate,
        };
        owe.push(Owed {
            kind,
            id: predicate.clone(),
        });
    }
}

/// "What do you know, what do you still owe?" computed from host facts.
pub fn know_owe(mission: &Mission, input: &KnowOweInput) -> Result<KnowOwe, Refusal> {
    let mut checks = BTreeMap::new();
    for check in &input.host_checks {
        if checks.insert(check.check_id.as_str(), check).is_some() {
            return Err(refuse(
                "KNOW_OWE_INPUT_INVALID",
                format!("host check {} appears twice", check.check_id),
            ));
        }
    }
    let mut know = Vec::new();
    let mut owe = Vec::new();
    predicate_ledger(mission, &checks, &mut know, &mut owe);
    let required: BTreeSet<&String> = mission.required_claim_ids.iter().collect();
    let optional: BTreeSet<&String> = mission.optional_claim_ids.iter().collect();
    for claim in distinct_ids("residual_claim_ids", &input.residual_claim_ids)? {
        let kind = if required.contains(&claim) {
            OweKind::RequiredClaimResidual
        } else if optional.contains(&claim) {
            OweKind::OptionalClaimResidual
        } else {
            OweKind::UndeclaredClaimResidual
        };
        owe.push(Owed { kind, id: claim });
    }
    for (name, values, kind) in [
        ("open_findings", &input.open_findings, OweKind::OpenFinding),
        ("missing_roles", &input.missing_roles, OweKind::MissingRole),
        ("not_measured", &input.not_measured, OweKind::NotMeasured),
    ] {
        for id in distinct_ids(name, values)? {
            owe.push(Owed { kind, id });
        }
    }
    owe.sort();
    let predicates: BTreeSet<&str> = mission.done_predicates.iter().map(String::as_str).collect();
    let extra_check_ids = checks
        .keys()
        .filter(|id| !predicates.contains(**id))
        .map(|id| (*id).to_owned())
        .collect();
    let verified_ceiling = if owe.is_empty() {
        Some(Disposition::Verified)
    } else if owe.iter().all(|o| o.kind == OweKind::OptionalClaimResidual) {
        Some(Disposition::VerifiedWithResiduals)
    } else {
        None
    };
    Ok(KnowOwe {
        schema_version: KNOW_OWE_SCHEMA.into(),
        mission_id: mission.mission_id.clone(),
        know,
        owe,
        extra_check_ids,
        verified_ceiling,
        authority_effect: "None".into(),
    })
}

fn to_value<T: Serialize>(value: &T) -> Result<Value, Refusal> {
    serde_json::to_value(value).map_err(|e| invalid(e.to_string()))
}

fn admitted_summary(admitted: &AdmittedScenePlan) -> Value {
    json!({
        "plan_id": admitted.plan.plan_id,
        "plan_sha256": admitted.plan_sha256,
        "mission_sha256": admitted.mission_sha256,
        "step_bound": admitted.step_bound,
        "dead_transition_ids": admitted.dead_transition_ids,
        "authority_effect": "None",
    })
}

fn steps_of(payload: &Value) -> Result<Vec<SceneStep>, Refusal> {
    serde_json::from_value(payload.get("steps").cloned().unwrap_or(json!([])))
        .map_err(|e| invalid(e.to_string()))
}

/// Host operations: `scene_plan_admit`, `scene_plan_walk`, `scene_plan_know_owe`,
/// `scene_plan_teamwork_default`.
pub fn host_execute(operation: &str, payload: &Value) -> Result<Value, Refusal> {
    match operation {
        "scene_plan_admit" => Ok(admitted_summary(&ScenePlan::admit(&payload["plan"])?)),
        "scene_plan_walk" => {
            let admitted = ScenePlan::admit(&payload["plan"])?;
            to_value(&walk(&admitted, &steps_of(payload)?)?)
        }
        "scene_plan_know_owe" => {
            let mission = AdmittedMission::admit(&payload["mission"])?;
            let input: KnowOweInput =
                serde_json::from_value(payload.get("input").cloned().unwrap_or(json!({})))
                    .map_err(|e| refuse("KNOW_OWE_INPUT_INVALID", e.to_string()))?;
            to_value(&know_owe(&mission.mission, &input)?)
        }
        "scene_plan_teamwork_default" => {
            let admitted = ScenePlan::teamwork_retinue_order()?;
            let mut out = admitted_summary(&admitted);
            out["plan"] = to_value(&admitted.plan)?;
            Ok(out)
        }
        _ => Err(refuse(
            "SCENE_PLAN_OPERATION_UNKNOWN",
            format!("unknown scene plan operation {operation}"),
        )),
    }
}
