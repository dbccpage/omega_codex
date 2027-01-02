//! Scene plans: admission, the walk against the shared transition rule, the shipped
//! default plans, and the Know/Owe ledger. AuthorityEffect: None.
use omega_woland::council::assemble_council;
use omega_woland::research_loop::mission::Mission;
use omega_woland::research_loop::routing::Disposition;
use omega_woland::scene_plan::{
    host_execute, know_owe, walk, KnowOweInput, OweKind, ScenePlan, SceneStep,
};
use omega_woland::stage::packets::{AgentResult, WorkPacket};
use omega_woland::stage::run::ProgressMeasure;
use serde_json::{json, Value};

const RETINUE_ROLE_ORDER: [&str; 22] = [
    "hella",
    "azazello",
    "natasha",
    "yaroslava",
    "begemot",
    "jeremy",
    "koroviev",
    "annushka",
    "polina",
    "bengalsky",
    "stravinsky",
    "liudmila",
    "levy_matvei",
    "aphranius",
    "pontius_pilate",
    "mark_ratslayer",
    "yeshua",
    "margarita",
    "abadonna",
    "master",
    "woland",
    "bezdomny",
];
const REVIEWERS: std::ops::Range<usize> = 6..21;

fn step(scene: &str, status: &str) -> SceneStep {
    SceneStep {
        scene_id: scene.into(),
        status: status.into(),
        residual_codes: vec![],
        progressed: true,
    }
}

fn coded(scene: &str, status: &str, code: &str) -> SceneStep {
    SceneStep {
        residual_codes: vec![code.into()],
        ..step(scene, status)
    }
}

fn intake_and_build() -> Vec<SceneStep> {
    let mut tape = vec![step("hella", "PASS")];
    for role in &RETINUE_ROLE_ORDER[1..5] {
        tape.push(step(role, "PROPOSED"));
    }
    tape.push(step("jeremy", "PROPOSED"));
    tape
}

fn cohort(tape: &mut Vec<SceneStep>, finding_at: Option<&str>) {
    for role in &RETINUE_ROLE_ORDER[REVIEWERS] {
        let status = if Some(*role) == finding_at {
            "FINDING"
        } else {
            "PASS"
        };
        tape.push(step(role, status));
    }
    let frontier = if finding_at.is_some() {
        "FINDING"
    } else {
        "PASS"
    };
    tape.push(step("host_cohort", frontier));
}

fn refusal_code(
    result: Result<impl std::fmt::Debug, omega_woland::stage::ports::Refusal>,
) -> String {
    result.expect_err("expected a refusal").code
}

#[test]
fn teamwork_default_admits_with_its_declared_bound() {
    let plan = ScenePlan::teamwork_retinue_order().unwrap();
    assert_eq!(plan.plan.plan_id, "teamwork_retinue_order_v1");
    // 6 intake/build steps, 4 cohorts of 15 reviewers plus the host read, 3 repairs, 1 learn.
    assert_eq!(plan.step_bound, 6 + 4 * 16 + 3 + 1);
    assert!(plan.dead_transition_ids.is_empty());
    assert!(plan.plan_sha256.starts_with("sha256:"));
}

#[test]
fn teamwork_nominal_walk_is_the_python_role_order() {
    let plan = ScenePlan::teamwork_retinue_order().unwrap();
    let mut tape = intake_and_build();
    cohort(&mut tape, None);
    tape.push(step("bezdomny", "PASS"));
    let walked = walk(&plan, &tape).unwrap();
    assert_eq!(walked.terminal_status, "COMPLETED");
    let roles: Vec<&str> = walked
        .moves
        .iter()
        .map(|m| m.scene_id.as_str())
        .filter(|s| *s != "host_cohort")
        .collect();
    assert_eq!(roles, RETINUE_ROLE_ORDER.to_vec());
}

#[test]
fn teamwork_repair_goes_back_to_the_first_reviewer() {
    let plan = ScenePlan::teamwork_retinue_order().unwrap();
    let mut tape = intake_and_build();
    cohort(&mut tape, Some("bengalsky"));
    tape.push(step("repair", "PROPOSED"));
    cohort(&mut tape, None);
    tape.push(step("bezdomny", "PASS"));
    let walked = walk(&plan, &tape).unwrap();
    assert_eq!(walked.terminal_status, "COMPLETED");
    assert_eq!(walked.visits["koroviev"], 2);
    assert_eq!(walked.visits["repair"], 1);
    let back = walked
        .moves
        .iter()
        .find(|m| m.scene_id == "repair")
        .unwrap();
    assert_eq!(back.next_scene_id.as_deref(), Some("koroviev"));
}

#[test]
fn teamwork_fourth_repair_is_refused_by_the_visit_bound() {
    let plan = ScenePlan::teamwork_retinue_order().unwrap();
    let mut tape = intake_and_build();
    for _ in 0..3 {
        cohort(&mut tape, Some("polina"));
        tape.push(step("repair", "PROPOSED"));
    }
    cohort(&mut tape, Some("polina"));
    let walked = walk(&plan, &tape).unwrap();
    assert_eq!(walked.terminal_status, "HOLD");
    assert_eq!(walked.current_scene_id, "host_cohort");
    assert_eq!(walked.visits["repair"], 4);
    // Nothing may follow the HOLD.
    tape.push(step("repair", "PROPOSED"));
    assert_eq!(
        refusal_code(walk(&plan, &tape)),
        "SCENE_PLAN_TAPE_PAST_TERMINAL"
    );
}

#[test]
fn a_tape_that_leaves_the_plan_is_refused() {
    let plan = ScenePlan::teamwork_retinue_order().unwrap();
    let skipped = vec![step("hella", "PASS"), step("natasha", "PROPOSED")];
    assert_eq!(
        refusal_code(walk(&plan, &skipped)),
        "SCENE_PLAN_TAPE_DIVERGED"
    );
    let bad_status = vec![step("hella", "FINDING")];
    assert_eq!(
        refusal_code(walk(&plan, &bad_status)),
        "SCENE_PLAN_STATUS_NOT_ALLOWED"
    );
    let partial = walk(&plan, &[step("hella", "PASS")]).unwrap();
    assert_eq!(partial.terminal_status, "RUNNING");
    assert_eq!(partial.current_scene_id, "azazello");
}

fn teamwork_raw() -> Value {
    serde_json::from_str(omega_woland::scene_plan::TEAMWORK_RETINUE_ORDER_V1).unwrap()
}

#[test]
fn admission_refuses_parallel_unreachable_and_authority() {
    let mut parallel = teamwork_raw();
    parallel["max_parallel"] = json!(2);
    assert_eq!(
        refusal_code(ScenePlan::admit(&parallel)),
        "SCENE_PLAN_PARALLEL_UNSUPPORTED"
    );

    let mut unreachable = teamwork_raw();
    let edges = unreachable["graph"]["transitions"].as_array_mut().unwrap();
    edges.retain(|e| e["transition_id"] != "host_cohort_to_repair");
    assert_eq!(
        refusal_code(ScenePlan::admit(&unreachable)),
        "SCENE_PLAN_UNREACHABLE_SCENE"
    );

    let mut authority = teamwork_raw();
    authority["authority_effect"] = json!("Admit");
    assert_eq!(
        refusal_code(ScenePlan::admit(&authority)),
        "SCENE_PLAN_INVALID"
    );

    let mut schema = teamwork_raw();
    schema["schema_version"] = json!("omega.woland.scene-plan.v0");
    assert_eq!(
        refusal_code(ScenePlan::admit(&schema)),
        "SCENE_PLAN_INVALID"
    );
}

fn council() -> omega_woland::council::CouncilAssembly {
    let canonical = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../../omega_engine_woland/the_master_and_margarita");
    let read = |name| {
        std::fs::read_to_string(canonical.join(name))
            .unwrap()
            .replace("\r\n", "\n")
    };
    assemble_council(&read("wolands_retinue.yaml"), &read("scenes.yaml")).unwrap()
}

#[test]
fn seven_act_council_plan_reports_its_dead_edge() {
    let plan = ScenePlan::from_council(&council()).unwrap();
    // t_3_fail_to_5 triggers only on HOLD and REFUSE, and both are council stop statuses.
    assert_eq!(plan.dead_transition_ids, vec!["t_3_fail_to_5".to_string()]);
    let tape = vec![
        coded("act1_perception", "PASS", "advance_to_debate"),
        coded("act2_retinue_debate", "FINDING", "continue_critique"),
        coded("act2_retinue_debate", "PASS", "advance_to_sieve"),
        coded("act3_epistemic_sieve", "PASS", "advance_to_sandbox"),
        coded("act4_sandbox", "PASS", "advance_to_verdict"),
        coded("act5_terminal_verdict", "PASS", "advance_to_intern"),
        coded("act6_intern_report", "PASS", "advance_to_crystallize"),
        step("act7_crystallization", "PASS"),
    ];
    let walked = walk(&plan, &tape).unwrap();
    assert_eq!(walked.terminal_status, "COMPLETED");
    assert_eq!(walked.visits["act2_retinue_debate"], 2);
}

fn agent_result(scene: &SceneStep) -> AgentResult {
    serde_json::from_value(json!({
        "agent_id": "parity_agent", "trust_domain": "PRODUCER", "scene_id": scene.scene_id,
        "work_packet_id": "sha256:5ff31e0b5eae62a930768881cb6ab6d1f7fbd818cf2344cefae5dc0ceab99ef0",
        "status": scene.status, "candidate_ids": [], "challenge_ids": [], "artifact_refs": [],
        "residual_codes": scene.residual_codes, "causal_parent_ids": [],
        "authority_effect": "None", "schema_version": "omega.oeas.agent-result.v1"
    }))
    .unwrap()
}

fn progress(made: bool) -> ProgressMeasure {
    serde_json::from_value(json!({
        "changed_state": if made { 1 } else { 0 }, "authority_effect": "None",
        "schema_version": "omega.oeas.progress-measure.v1"
    }))
    .unwrap()
}

/// The walk and `DeterministicScheduler` agree step by step on the council graph.
#[test]
fn walk_matches_the_deterministic_scheduler_on_the_council() {
    let assembly = council();
    let plan = ScenePlan::from_council(&assembly).unwrap();
    let scheduler = assembly.scheduler().unwrap();
    let fixture: Value =
        serde_json::from_str(include_str!("fixtures/python_complete_bout_v1.json")).unwrap();
    let packet: WorkPacket =
        serde_json::from_value(fixture["vectors"][0]["packet"].clone()).unwrap();
    let tapes = vec![
        vec![
            coded("act1_perception", "PASS", "advance_to_debate"),
            coded("act2_retinue_debate", "FINDING", "continue_critique"),
            coded("act2_retinue_debate", "FINDING", "advance_to_sieve"),
            coded("act3_epistemic_sieve", "PROPOSED", "advance_to_sandbox"),
            coded("act4_sandbox", "PASS", "advance_to_verdict"),
        ],
        vec![coded("act1_perception", "PASS", "unknown_code")],
        vec![
            coded("act1_perception", "PASS", "advance_to_debate"),
            step("act2_retinue_debate", "HOLD"),
        ],
        vec![
            coded("act1_perception", "PROPOSED", "advance_to_debate"),
            SceneStep {
                progressed: false,
                ..coded("act2_retinue_debate", "FINDING", "continue_critique")
            },
            SceneStep {
                progressed: false,
                ..coded("act2_retinue_debate", "FINDING", "continue_critique")
            },
        ],
    ];
    let mut tapes = tapes;
    // Five dry critique rounds reach the council's max_dry_rounds and end in HOLD.
    let mut dry = vec![coded("act1_perception", "PASS", "advance_to_debate")];
    for _ in 0..5 {
        dry.push(SceneStep {
            progressed: false,
            ..coded("act2_retinue_debate", "FINDING", "continue_critique")
        });
    }
    tapes.push(dry);
    for tape in tapes {
        let mut state = scheduler.start("parity", &packet).unwrap();
        let walked = walk(&plan, &tape).unwrap();
        for (index, item) in tape.iter().enumerate() {
            state = scheduler
                .advance(&state, &agent_result(item), &progress(item.progressed))
                .unwrap();
            let mv = &walked.moves[index];
            assert_eq!(state.terminal_status(), &mv.terminal_status, "step {index}");
            if let Some(next) = &mv.next_scene_id {
                assert_eq!(state.current_scene_id(), next, "step {index}");
            }
        }
        assert_eq!(state.current_scene_id(), &walked.current_scene_id);
        assert_eq!(state.terminal_status(), &walked.terminal_status);
        for visit in state.visit_counts() {
            assert_eq!(walked.visits[visit.scene_id()], *visit.count());
        }
    }
}

fn mission(optional: &[&str]) -> Mission {
    serde_json::from_value(json!({
        "mission_id": "FIXTURE_MISSION", "run_id": "FIXTURE", "original_seed_ref": "seed.txt",
        "original_question": "fixture scope", "lane": "mixed",
        "required_claim_ids": ["CLAIM_A"], "done_predicates": ["provenance", "scope"],
        "owned_paths": ["runs/FIXTURE/"], "forbidden_surfaces": ["sources/"],
        "source_inventory": "audit/source_inventory.yaml",
        "capability_bindings": {"local_read": "bound"},
        "verifier_routes": {"CLAIM_A": "exact fixture inspection"},
        "budget": {"max_rounds": 3, "max_model_calls": 32, "max_total_tokens": 120000,
                   "max_cost_microusd": 0, "max_stalled_rounds": 2},
        "retention_policy": "keep everything", "optional_claim_ids": optional,
    }))
    .unwrap()
}

fn checks(rows: Value) -> KnowOweInput {
    serde_json::from_value(json!({"host_checks": rows})).unwrap()
}

#[test]
fn know_owe_names_what_is_known_and_what_is_owed() {
    let all = checks(json!([
        {"check_id": "provenance", "status": "PASS", "evidence_refs": ["sha256:aa"]},
        {"check_id": "scope", "status": "PASS", "evidence_refs": ["sha256:bb"]},
        {"check_id": "lint", "status": "PASS", "evidence_refs": ["sha256:cc"]},
    ]));
    let done = know_owe(&mission(&[]), &all).unwrap();
    assert_eq!(done.know.len(), 2);
    assert!(done.owe.is_empty());
    assert_eq!(done.extra_check_ids, vec!["lint".to_string()]);
    assert_eq!(done.verified_ceiling, Some(Disposition::Verified));

    let mut optional = all.clone();
    optional.residual_claim_ids = vec!["CLAIM_B".into()];
    let report = know_owe(&mission(&["CLAIM_B"]), &optional).unwrap();
    assert_eq!(
        report.verified_ceiling,
        Some(Disposition::VerifiedWithResiduals)
    );

    let thin = checks(json!([
        {"check_id": "provenance", "status": "PASS", "evidence_refs": []},
        {"check_id": "scope", "status": "FAIL", "evidence_refs": ["sha256:bb"]},
    ]));
    let mut owed = thin;
    owed.open_findings = vec!["F-1".into()];
    owed.missing_roles = vec!["aphranius".into()];
    owed.not_measured = vec!["gamma2".into()];
    owed.residual_claim_ids = vec!["CLAIM_A".into(), "CLAIM_X".into()];
    let report = know_owe(&mission(&[]), &owed).unwrap();
    assert!(report.know.is_empty());
    let kinds: Vec<OweKind> = report.owe.iter().map(|o| o.kind).collect();
    assert_eq!(
        kinds,
        vec![
            OweKind::FailedPredicate,
            OweKind::PassWithoutEvidence,
            OweKind::RequiredClaimResidual,
            OweKind::UndeclaredClaimResidual,
            OweKind::OpenFinding,
            OweKind::MissingRole,
            OweKind::NotMeasured,
        ]
    );
    assert_eq!(report.verified_ceiling, None);

    let none = know_owe(&mission(&[]), &KnowOweInput::default()).unwrap();
    assert!(none
        .owe
        .iter()
        .all(|o| o.kind == OweKind::UndischargedPredicate));
    assert_eq!(none.owe.len(), 2);

    let twice = checks(json!([
        {"check_id": "scope", "status": "PASS", "evidence_refs": ["sha256:bb"]},
        {"check_id": "scope", "status": "FAIL", "evidence_refs": []},
    ]));
    assert_eq!(
        refusal_code(know_owe(&mission(&[]), &twice)),
        "KNOW_OWE_INPUT_INVALID"
    );
}

#[test]
fn host_operations_round_trip() {
    let default = host_execute("scene_plan_teamwork_default", &json!({})).unwrap();
    let admitted = host_execute("scene_plan_admit", &json!({"plan": default["plan"]})).unwrap();
    assert_eq!(admitted["plan_sha256"], default["plan_sha256"]);
    let walked = host_execute(
        "scene_plan_walk",
        &json!({"plan": default["plan"], "steps": [{"scene_id": "hella", "status": "PASS"}]}),
    )
    .unwrap();
    assert_eq!(walked["current_scene_id"], "azazello");
    assert_eq!(walked["authority_effect"], "None");
    let mission = serde_json::to_value(mission(&[])).unwrap();
    let owe = host_execute(
        "scene_plan_know_owe",
        &json!({"mission": mission, "input": {}}),
    )
    .unwrap();
    assert_eq!(owe["verified_ceiling"], Value::Null);
    assert_eq!(
        refusal_code(host_execute("scene_plan_unknown", &json!({}))),
        "SCENE_PLAN_OPERATION_UNKNOWN"
    );
}
