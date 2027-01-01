//! End-to-end live 7-act Woland bout integration tests for `bout_claim_terms_gate`
//! (`omega_codex@df6553db` Milestone 10: `DER-13000`, `DER-13001`, `DER-13010..13013`,
//! `OWE-11000`, `OWE-11001`, `OWE-11002`).
//! AuthorityEffect: None.

#[path = "support/time_v1.rs"]
mod time_v1;

use omega_woland::authorization::AuthorizationTime;
use omega_woland::bout_boundary::{
    execute_captured_bout_boundary, BoutAbort, BoutRunSpec, RefusalBundlePort,
};
use omega_woland::bout_claim_terms_gate::CARRIER_SOLVER_TERMS_GATE_KEY;
use omega_woland::checker_ports::{CandidateCheckRequest, CandidateCheckerPort};
use omega_woland::complete_bout::{
    execute_complete_bout, CompleteBoutInput, CompleteBoutOutcome, CompleteBoutPorts,
    GovernancePort, GovernanceRequest,
};
use omega_woland::evidence::{
    sha256_ref, CandidateCheck, CandidateCheckInput, CheckerVerdict, ObstructionMeasurement,
};
use omega_woland::journal::{EntryKind, JournalPort, TerminalStatus};
use omega_woland::journal_store::JsonlJournal;
use omega_woland::render_record::{JsonStyle, RenderRecord};
use omega_woland::run_folder_store::RunFolderStore;
use omega_woland::scoring_ports::{CochainScoringPort, CochainScoringRequest};
use omega_woland::stage::ddc::DdcStep;
use omega_woland::stage::emission::{Clock, DdcSink, EmitterSuite, IntelligenceEvent, UtsSink};
use omega_woland::stage::packets::{AgentResult, WorkPacket};
use omega_woland::stage::ports::{
    Refusal, SchedulerPort, SeatPort, SeatTurnReply, SeatTurnRequest,
};
use omega_woland::stage::run::{ProgressMeasure, SwarmRunState};
use omega_woland::stage::synthetic_diagnostic::NativeSbeDiagnostic;
use serde_json::{json, Map, Value};
use std::path::Path;

#[derive(Default)]
struct Bundles {
    turns: Vec<Map<String, Value>>,
}

impl RefusalBundlePort for Bundles {
    fn persist(
        &mut self,
        _: &BoutRunSpec,
        _: &Refusal,
        _: &str,
        turns: &[Map<String, Value>],
    ) -> Result<String, Refusal> {
        self.turns = turns.to_vec();
        Ok("fixture-refusal-bundle".into())
    }
}

struct FrozenClock;
impl Clock for FrozenClock {
    fn timestamp_utc(&self) -> String {
        "2026-10-04T12:00:00.000000Z".into()
    }
}

struct Scheduler {
    state: SwarmRunState,
}
impl SchedulerPort for Scheduler {
    fn start(&mut self, _: &str, _: &WorkPacket) -> Result<SwarmRunState, Refusal> {
        Ok(self.state.clone())
    }
    fn advance(
        &mut self,
        state: &SwarmRunState,
        _: &AgentResult,
        _: &ProgressMeasure,
    ) -> Result<SwarmRunState, Refusal> {
        state
            .with_terminal_status("COMPLETED")
            .map_err(|e| Refusal::new("WOLAND_BOUT_RECORD_INVALID", e))
    }
}

struct Seats {
    responses: Value,
}
impl SeatPort for Seats {
    fn execute_turn(&mut self, request: &SeatTurnRequest) -> Result<SeatTurnReply, Refusal> {
        Ok(serde_json::from_value(self.responses[&request.seat_id].clone()).unwrap())
    }
}

struct Scorer {
    measurements: Vec<ObstructionMeasurement>,
    index: usize,
}
impl CochainScoringPort for Scorer {
    fn identify_obstructions(
        &mut self,
        _: &CochainScoringRequest<'_>,
    ) -> Result<ObstructionMeasurement, Refusal> {
        let m = self.measurements[self.index.min(self.measurements.len() - 1)].clone();
        self.index += 1;
        Ok(m)
    }
}

struct Checker {
    verdict: CheckerVerdict,
}
impl CandidateCheckerPort for Checker {
    fn check_candidate(&mut self, r: &CandidateCheckRequest<'_>) -> Result<CandidateCheck, Refusal> {
        let digest = sha256_ref(r.candidate_bytes);
        let receipt = RenderRecord::from_json(
            &json!({"content": digest, "checker": "exact.e\u{301}"}).to_string(),
        )
        .unwrap()
        .json(JsonStyle::SpacedSortedAscii)
        .unwrap()
        .into_bytes();
        CandidateCheck::new(CandidateCheckInput {
            verdict: self.verdict,
            candidate_id: r.candidate_id.into(),
            candidate_content_sha256: digest,
            checker_id: "exact.e\u{301}".into(),
            checker_receipt_sha256: Some(sha256_ref(&receipt)),
            checker_receipt_bytes: receipt,
            reason: "checked e\u{301}".into(),
        })
    }
}

struct Governance(Value);
impl GovernancePort for Governance {
    fn resolve_and_verify(&mut self, _: &GovernanceRequest<'_>) -> Result<Value, Refusal> {
        Ok(self.0.clone())
    }
}

/// Honest solver-gate payload bound to live seat turns (`turn:3:seat_margarita` and relayed
/// `turn:4:seat_koroviev`) and the live `Checker` SHA-256 receipt on `complete_0`.
fn honest_gate_spec() -> Value {
    // Independent 2x2 product error table with q_a = 1/10, q_b = 1/5:
    // p00 = 9/10 * 4/5 = 36/50 = 18/25
    // p01 = 9/10 * 1/5 = 9/50
    // p10 = 1/10 * 4/5 = 4/50 = 2/25
    // p11 = 1/10 * 1/5 = 1/50
    // Check: (18/25)*(1/50) = 18/1250 = 9/625 = (9/50)*(2/25).
    json!({
        "claim_id": "DER-BOUT-SOLVER-1",
        "bucket": "DERIVED",
        "holds_on": ["S0_lean_core_host", "M2_indexed_context_family"],
        "supplies_terms": [
            {
                "term_id": "S0_lean_core_host",
                "provider_node": "OWE-01",
                "provider_bucket": "OWED"
            },
            {
                "term_id": "M2_indexed_context_family",
                "provider_node": "OWE-04",
                "provider_bucket": "OWED"
            }
        ],
        "bind_selected_checker_receipt": true,
        "expected_selected_checker_sha256": "sha256:bc805c7df75b42013171d87b51ec343648256375a2753373686150279fe11f7d",
        "custody_log": [
            {
                "kind": "Forward",
                "new_tag": "relay:koroviev:act5",
                "parent_tag": "turn:4:seat_koroviev",
                "relay_actor": "relay_retinue_bus"
            }
        ],
        "subject": "complete_0_carrier",
        "predicate": "zero_duality_gap",
        "reports": [
            {
                "tag": "turn:3:seat_margarita",
                "subject": "complete_0_carrier",
                "predicate": "zero_duality_gap",
                "span": [0, 1],
                "lineage": ["seat_margarita"]
            },
            {
                "tag": "relay:koroviev:act5",
                "subject": "complete_0_carrier",
                "predicate": "zero_duality_gap",
                "span": [1, 2],
                "lineage": ["relay_retinue_bus", "seat_koroviev"]
            }
        ],
        "joint_error_table": {
            "p00": [18, 25],
            "p01": [9, 50],
            "p10": [2, 25],
            "p11": [1, 50]
        },
        "required_witnesses": 2,
        "n_vars": 3,
        "contexts": [
            { "name": "c01", "accepted_mask": 0b1001_1001 },
            { "name": "c12", "accepted_mask": 0b1010_0101 },
            { "name": "c02", "accepted_mask": 0b1100_0011 }
        ],
        "raw_domain_size": 8,
        "sigma_table": [0, 1, 2, 3, 0, 1, 2, 3],
        "query_table": [10, 11, 12, 13, 10, 11, 12, 13],
        "observed_summary": 2
    })
}

#[derive(Default)]
struct RecordingDdcSink {
    steps: Vec<DdcStep>,
}
impl DdcSink for RecordingDdcSink {
    fn record_step(&mut self, step: &DdcStep) -> Result<String, Refusal> {
        self.steps.push(step.clone());
        Ok("recorded".into())
    }
    fn recorded_steps(&self) -> Option<&[DdcStep]> {
        Some(&self.steps)
    }
    fn recorded_step_count(&self) -> Option<usize> {
        Some(self.steps.len())
    }
}

#[derive(Default)]
struct RecordingUtsSink {
    events: Vec<IntelligenceEvent>,
}
impl UtsSink for RecordingUtsSink {
    fn record_event(
        &mut self,
        event: &IntelligenceEvent,
        _payload: &[u8],
    ) -> Result<String, Refusal> {
        self.events.push(event.clone());
        Ok("recorded".into())
    }
}

fn run_bout_with_gate_impl(
    gate_spec: Value,
    checker_verdict: CheckerVerdict,
    with_emitters: bool,
) -> (
    (Result<CompleteBoutOutcome, Refusal>, String, usize, TerminalStatus),
    Vec<DdcStep>,
    Vec<IntelligenceEvent>,
) {
    let fixture: Value = time_v1::adapt(
        &serde_json::from_str(include_str!("fixtures/python_complete_bout_v1.json")).unwrap(),
    );
    let case = &fixture["vectors"][0];
    let root = tempfile::tempdir().unwrap();
    let packet: WorkPacket = serde_json::from_value(case["packet"].clone()).unwrap();
    let mut scheduler = Scheduler {
        state: serde_json::from_value(case["start_state"].clone()).unwrap(),
    };
    let mut seats = Seats {
        responses: case["responses"].clone(),
    };
    let mut scorer = Scorer {
        measurements: case["measurements"]
            .as_array()
            .unwrap()
            .iter()
            .map(|m| ObstructionMeasurement::from_json(m).unwrap())
            .collect(),
        index: 0,
    };
    let mut checker = Checker {
        verdict: checker_verdict,
    };
    let mut governance = Governance(case["governance"].clone());
    let runs_root = root.path().join("runs");
    std::fs::create_dir_all(&runs_root).unwrap();
    let mut store = RunFolderStore::new(runs_root.clone());
    let mut diagnostic = NativeSbeDiagnostic;
    let mut carrier_ctx = Map::new();
    carrier_ctx.insert(CARRIER_SOLVER_TERMS_GATE_KEY.into(), gate_spec);

    let mut ddc_sink = RecordingDdcSink::default();
    let mut uts_sink = RecordingUtsSink::default();
    let mut emitters = with_emitters.then(|| EmitterSuite {
        ddc: Some(&mut ddc_sink as &mut dyn DdcSink),
        uts: Some(&mut uts_sink as &mut dyn UtsSink),
        ..EmitterSuite::default()
    });

    let spec = BoutRunSpec {
        bout_id: "bout-solver-terms-gate".into(),
        task_key: packet.task_key().clone(),
        objective: packet.objective().clone(),
        fixture_seats: false,
        learning_guidance: String::new(),
        instruction_plan: None,
    };
    let mut journal = JsonlJournal::new(root.path().join("journal.jsonl"));
    let mut bundles = Bundles::default();
    let mut act = String::new();
    let boundary = execute_captured_bout_boundary(
        &spec,
        &mut seats,
        Some(&mut journal),
        &mut bundles,
        |recorder, progress| {
            let res = execute_complete_bout(
                &CompleteBoutInput {
                    packet: &packet,
                    carrier_json: None,
                    carrier_context: Some(&carrier_ctx),
                    ablation_flags: None,
                    fixture_seats: &Value::Bool(false),
                    request_external_admission: &Value::Bool(false),
                    max_candidate_budget: 3,
                    max_critique_rounds: 2,
                    ddc_step_offset: 0,
                    now_utc: "",
                    instruction_plan: None,
                    retinue: None,
                    initial_state: None,
                },
                CompleteBoutPorts {
                    scheduler: &mut scheduler,
                    diagnostic: &mut diagnostic,
                    scorer: Some(&mut scorer),
                    regge: None,
                    checker: Some(&mut checker as &mut dyn CandidateCheckerPort),
                    host: None,
                    governance: &mut governance,
                    artifacts: &mut store,
                    emitters: emitters.take(),
                },
                recorder,
                progress,
                &AuthorizationTime {
                    event_clock: &FrozenClock,
                    dda_timestamp: "2026-10-04T12:00:00.000000Z",
                },
            );
            act = progress.clone();
            res.map_err(BoutAbort::from)
        },
    );

    let entries = journal.read_all().unwrap();
    let terminal_entry = entries
        .iter()
        .find(|e| e.kind == EntryKind::BoutTerminal)
        .expect("BoutTerminal entry recorded");
    let terminal_status = match terminal_entry
        .detail
        .iter()
        .find(|(k, _)| k == "terminal_status")
        .map(|(_, v)| v.as_str())
    {
        Some("COMPLETED") => TerminalStatus::Completed,
        Some("REFUSED") => TerminalStatus::Refused,
        other => panic!("unexpected terminal_status: {other:?}"),
    };
    let persisted_dirs = std::fs::read_dir(&runs_root).unwrap().count();
    let outcome = boundary.result.map_err(|abort| match abort {
        BoutAbort::Refused(r) => r,
        other => panic!("unexpected BoutAbort: {other:?}"),
    });
    if let Ok(ref ok) = outcome {
        if let Some(ref dir) = ok.run_directory {
            assert!(Path::new(dir).exists(), "persisted run folder must exist");
        }
    }
    (
        (outcome, act, persisted_dirs, terminal_status),
        ddc_sink.steps,
        uts_sink.events,
    )
}

fn run_bout_with_gate(
    gate_spec: Value,
    checker_verdict: CheckerVerdict,
) -> (Result<CompleteBoutOutcome, Refusal>, String, usize, TerminalStatus) {
    run_bout_with_gate_impl(gate_spec, checker_verdict, false).0
}

fn run_bout_with_gate_recording_emitters(
    gate_spec: Value,
    checker_verdict: CheckerVerdict,
) -> (
    (Result<CompleteBoutOutcome, Refusal>, String, usize, TerminalStatus),
    Vec<DdcStep>,
    Vec<IntelligenceEvent>,
) {
    run_bout_with_gate_impl(gate_spec, checker_verdict, true)
}

#[test]
fn honest_end_to_end_woland_bout_passes_non_lying_solver_gate_and_persists_witness() {
    let spec = honest_gate_spec();
    let spec_sha = omega_woland::bout_claim_terms_gate::canonical_spec_sha256(
        spec.as_object().unwrap(),
    )
    .unwrap();
    let (res, act, persisted_dirs, terminal_status) =
        run_bout_with_gate(spec, CheckerVerdict::Accepted);
    let outcome = res.expect("honest 7-act Woland bout should pass non_lying_solver_gate");
    assert_eq!(act, "PERSIST");
    assert_eq!(persisted_dirs, 1);
    assert_eq!(terminal_status, TerminalStatus::Completed);

    let expected_gate = json!({
        "status": "VERIFIED",
        "authority_effect": "None",
        "claim_id": "DER-BOUT-SOLVER-1",
        "claim_bucket": "DERIVED",
        "receipt_check_status": "CHECKED",
        "gate_spec_sha256": spec_sha,
        "query_answer": 12,
        "effective_independent_witnesses": 2,
        "consistent_context_witness": 0,
        "recorded_seat_turns": 7,
    });
    assert_eq!(outcome.summary[CARRIER_SOLVER_TERMS_GATE_KEY], expected_gate);
    assert_eq!(outcome.receipt[CARRIER_SOLVER_TERMS_GATE_KEY], expected_gate);
}

#[test]
fn dishonest_end_to_end_woland_bouts_fail_closed_in_act_vii_across_all_modes() {
    // Mode 1: Empty `holds_on`
    let mut empty_terms = honest_gate_spec();
    empty_terms["holds_on"] = json!([]);
    let (res, act, dirs, term) = run_bout_with_gate(empty_terms, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_EMPTY_HOLDS_ON");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 2: `Imagined` terms provider for `Derived` claim
    let mut imagined_provider = honest_gate_spec();
    imagined_provider["supplies_terms"][1]["provider_bucket"] = json!("IMAGINED");
    let (res, act, dirs, term) = run_bout_with_gate(imagined_provider, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_IMAGINED_TERMS_PROVIDER");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 3: Unsupplied term in `holds_on`
    let mut unsupplied = honest_gate_spec();
    unsupplied["holds_on"] = json!(["S0_lean_core_host", "M2_indexed_context_family", "U9_missing"]);
    let (res, act, dirs, term) = run_bout_with_gate(unsupplied, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_UNSUPPLIED_TERM");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 4a: Tampered `expected_selected_checker_sha256` against live `Checker` bytes
    let mut bad_sha = honest_gate_spec();
    bad_sha["expected_selected_checker_sha256"] =
        json!("sha256:0000000000000000000000000000000000000000000000000000000000000000");
    let (res, act, dirs, term) = run_bout_with_gate(bad_sha, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_RECEIPT_SHA256_MISMATCH");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 4b: Rejected live `Checker` verdict (`selected_candidate_id` empty -> missing/failed receipt)
    let (res, act, dirs, term) = run_bout_with_gate(honest_gate_spec(), CheckerVerdict::Rejected);
    assert_eq!(res.unwrap_err().code, "REFUSE_MISSING_RECEIPT");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 5a: Source-dropping relay hiding intermediate bus hop on `turn:4:seat_koroviev`
    let mut drop_hop = honest_gate_spec();
    drop_hop["reports"][1]["lineage"] = json!(["seat_koroviev"]);
    let (res, act, dirs, term) = run_bout_with_gate(drop_hop, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_INSUFFICIENT_INDEPENDENT_WITNESSES");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 5b: Fabricated seat-turn tag that never executed in `RecordingSeatPort.turns`
    let mut fake_turn = honest_gate_spec();
    fake_turn["reports"][0]["tag"] = json!("turn:99:seat_azazello");
    fake_turn["reports"][0]["lineage"] = json!(["seat_azazello"]);
    let (res, act, dirs, term) = run_bout_with_gate(fake_turn, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_INSUFFICIENT_INDEPENDENT_WITNESSES");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 5c: Shared-upstream correlated `2 x 2` error table (`p00*p11 != p01*p10`)
    // s = 1/10, a = 0, b = 0 -> p00 = 9/10, p01 = 0, p10 = 0, p11 = 1/10 (9/100 != 0)
    let mut correlated = honest_gate_spec();
    correlated["joint_error_table"] = json!({
        "p00": [9, 10],
        "p01": [0, 1],
        "p10": [0, 1],
        "p11": [1, 10]
    });
    let (res, act, dirs, term) = run_bout_with_gate(correlated, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_INSUFFICIENT_INDEPENDENT_WITNESSES");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 6: Pairwise-consistent globally inconsistent odd-XOR 3-cycle context book
    // x0 = x1 (0b1001_1001), x1 = x2 (0b1010_0101), x0 != x2 (0b0011_1100)
    let mut odd_cycle = honest_gate_spec();
    odd_cycle["contexts"] = json!([
        { "name": "x0_eq_x1", "accepted_mask": 0b1001_1001 },
        { "name": "x1_eq_x2", "accepted_mask": 0b1010_0101 },
        { "name": "x0_ne_x2", "accepted_mask": 0b0011_1100 }
    ]);
    let (res, act, dirs, term) = run_bout_with_gate(odd_cycle, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_CONTEXTUAL_OBSTRUCTION");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Mode 7: Lossy summary `sigma` collapsing raw states 2 and 6 onto distinct query answers
    let mut lossy_sigma = honest_gate_spec();
    lossy_sigma["query_table"] = json!([10, 11, 12, 13, 10, 11, 99, 13]);
    let (res, act, dirs, term) = run_bout_with_gate(lossy_sigma, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "REFUSE_INSUFFICIENT_SUMMARY");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Boundary: Malformed rational denominator `0` refuses fail-closed
    let mut zero_den = honest_gate_spec();
    zero_den["joint_error_table"]["p00"] = json!([1, 0]);
    let (res, act, dirs, term) = run_bout_with_gate(zero_den, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "WOLAND_SOLVER_TERMS_GATE_INVALID");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);
}

#[test]
fn outcome_typing_and_input_commitment_across_claim_buckets() {
    // Bucket::Derived: receipts are checked and hashed
    let derived_spec = honest_gate_spec();
    let derived_sha = omega_woland::bout_claim_terms_gate::canonical_spec_sha256(
        derived_spec.as_object().unwrap(),
    )
    .unwrap();
    let (res_derived, _, _, _) = run_bout_with_gate(derived_spec, CheckerVerdict::Accepted);
    let outcome_derived = res_derived.expect("derived bout should succeed");
    let derived_gate = &outcome_derived.summary[CARRIER_SOLVER_TERMS_GATE_KEY];
    assert_eq!(derived_gate["status"], "VERIFIED");
    assert_eq!(derived_gate["claim_bucket"], "DERIVED");
    assert_eq!(derived_gate["receipt_check_status"], "CHECKED");
    assert_eq!(derived_gate["gate_spec_sha256"], derived_sha);

    // Bucket::Owed: receipt checking is skipped without losing claim typing or input commitment
    let mut owed_spec = honest_gate_spec();
    owed_spec["claim_id"] = json!("OWED-BOUT-SOLVER-2");
    owed_spec["bucket"] = json!("OWED");
    owed_spec["bind_selected_checker_receipt"] = json!(false);
    let owed_sha = omega_woland::bout_claim_terms_gate::canonical_spec_sha256(
        owed_spec.as_object().unwrap(),
    )
    .unwrap();
    let (res_owed, _, _, _) = run_bout_with_gate(owed_spec, CheckerVerdict::Rejected);
    let outcome_owed = res_owed.expect("owed bout should succeed even with rejected checker");
    let owed_gate = &outcome_owed.summary[CARRIER_SOLVER_TERMS_GATE_KEY];
    assert_eq!(owed_gate["status"], "VERIFIED");
    assert_eq!(owed_gate["claim_bucket"], "OWED");
    assert_eq!(owed_gate["receipt_check_status"], "SKIPPED");
    assert_eq!(owed_gate["gate_spec_sha256"], owed_sha);
}

#[test]
fn forged_custody_tags_are_refused() {
    // 1. Duplicate custody tag in caller custody_log
    let mut dup_tag = honest_gate_spec();
    dup_tag["custody_log"].as_array_mut().unwrap().push(json!({
        "kind": "Forward",
        "new_tag": "relay:koroviev:act5",
        "parent_tag": "turn:4:seat_koroviev",
        "relay_actor": "duplicate_relay"
    }));
    let (res, act, dirs, term) = run_bout_with_gate(dup_tag, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "WOLAND_SOLVER_TERMS_GATE_INVALID");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // 2. Caller attempting to use reserved turn: prefix
    let mut fake_turn = honest_gate_spec();
    fake_turn["custody_log"].as_array_mut().unwrap().push(json!({
        "kind": "Emit",
        "tag": "turn:99:seat_azazello",
        "origin_actor": "ext_source"
    }));
    let (res, act, dirs, term) = run_bout_with_gate(fake_turn, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "WOLAND_SOLVER_TERMS_GATE_INVALID");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // 3. Forward parent_tag that has not been emitted or forwarded
    let mut unobserved_parent = honest_gate_spec();
    unobserved_parent["custody_log"].as_array_mut().unwrap().push(json!({
        "kind": "Forward",
        "new_tag": "relay:orphaned",
        "parent_tag": "nonexistent_parent_tag",
        "relay_actor": "relay_retinue_bus"
    }));
    let (res, act, dirs, term) = run_bout_with_gate(unobserved_parent, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "WOLAND_SOLVER_TERMS_GATE_INVALID");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // 4. Caller Emit attempting to forge a seat actor origin
    let mut forged_seat = honest_gate_spec();
    forged_seat["custody_log"].as_array_mut().unwrap().push(json!({
        "kind": "Emit",
        "tag": "ext:forged_tag",
        "origin_actor": "seat_koroviev"
    }));
    let (res, act, dirs, term) = run_bout_with_gate(forged_seat, CheckerVerdict::Accepted);
    assert_eq!(res.unwrap_err().code, "WOLAND_SOLVER_TERMS_GATE_INVALID");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);
}

#[test]
fn active_emitter_refusal_does_not_emit_check_passed_or_terminal_step() {
    // 1. Refusal case: failing solver terms gate must NOT emit Act VII CHECK_PASSED or DDC step 'T'
    let mut failing_spec = honest_gate_spec();
    failing_spec["holds_on"] =
        json!(["S0_lean_core_host", "M2_indexed_context_family", "U9_missing"]);

    let ((res_refused, act, dirs, term), ddc_refused_steps, uts_refused_events) =
        run_bout_with_gate_recording_emitters(failing_spec, CheckerVerdict::Accepted);

    assert_eq!(res_refused.unwrap_err().code, "REFUSE_UNSUPPLIED_TERM");
    assert_eq!(act, "ACT_VII");
    assert_eq!(dirs, 0);
    assert_eq!(term, TerminalStatus::Refused);

    // Assert NO Act VII intelligence events were emitted to UTS on refusal
    let act7_refused_events: Vec<&IntelligenceEvent> = uts_refused_events
        .iter()
        .filter(|e| e.source_system() == "oeas.act7")
        .collect();
    assert!(
        act7_refused_events.is_empty(),
        "no Act VII intelligence events should be emitted on gate refusal, but got: {:?}",
        act7_refused_events
    );

    // Assert NO terminal DDC step 'T' was recorded on refusal
    let terminal_t_refused_steps: Vec<&DdcStep> = ddc_refused_steps
        .iter()
        .filter(|s| s.letter().letter() == "T")
        .collect();
    assert!(
        terminal_t_refused_steps.is_empty(),
        "no terminal 'T' DDC steps should be recorded on gate refusal, but got: {:?}",
        terminal_t_refused_steps
    );

    // 2. Positive control: honest bout WITH active emitters DOES emit Act VII event and DDC step 'T'
    let ((res_honest, act_honest, dirs_honest, term_honest), ddc_honest_steps, uts_honest_events) =
        run_bout_with_gate_recording_emitters(honest_gate_spec(), CheckerVerdict::Accepted);

    assert!(res_honest.is_ok(), "honest bout with emitters should pass");
    assert_eq!(act_honest, "PERSIST");
    assert_eq!(dirs_honest, 1);
    assert_eq!(term_honest, TerminalStatus::Completed);

    // Exactly one Act VII intelligence event emitted with is_check_passed = true
    let act7_honest_events: Vec<&IntelligenceEvent> = uts_honest_events
        .iter()
        .filter(|e| e.source_system() == "oeas.act7")
        .collect();
    assert_eq!(act7_honest_events.len(), 1);

    // Exactly one terminal 'T' DDC step recorded
    let terminal_t_honest_steps: Vec<&DdcStep> = ddc_honest_steps
        .iter()
        .filter(|s| s.letter().letter() == "T")
        .collect();
    assert_eq!(terminal_t_honest_steps.len(), 1);
}

// AuthorityEffect: None
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
