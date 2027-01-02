//! Stage 8 integration, reunion-fixture, adversarial-vector, Woland cross-check,
//! and source-hygiene tests for `omega_solvers::cert_reasoning_gates`.
//!
//! AuthorityEffect: None.

use omega_solvers::cert_reasoning_gates::{
    check_closure_gate, check_descent_gate, check_determination_claim_custody_gate,
    check_holonomy_gate, compute_custody_hop_digest, verify_woland_cross_check,
    BundledGateArtifact, ClaimBucket, ClaimSpec, ClosedWalkSpec, ClosureGateInput,
    DescentGateInput, DeterminationGateInput, DirectedLink, EvidenceSpan, GateContext, GateKind,
    GateOutcome, GateRefusalReceipt, HolonomyGateInput, LocalCheckerReceipt, ObservationReport,
    OmegaGateBundle, RecordFiberSpec, RefusalCode, RefusalWitnessPayload, TermBookSpec,
    WalkDirection, WalkStep, WolandCrossCheckCertificate, MAX_HOLONOMY_TOTAL_WALK_STEPS,
    MAX_HOLONOMY_WALK_STEPS,
};
use std::fs;
use std::path::Path;

const OMEGA_CHECKER: &str = "omega-stage8-checker-v1";
const WOLAND_CHECKER: &str = "woland-stage8-checker-v1";

fn default_terms() -> Vec<String> {
    vec!["S0_lean_core_host".to_string()]
}

fn make_context(claim_id: &str) -> GateContext {
    GateContext::new(claim_id, default_terms(), OMEGA_CHECKER)
}

fn assert_valid_refusal(
    receipt: &GateRefusalReceipt,
    expected_gate: GateKind,
    expected_code: RefusalCode,
) {
    assert_eq!(receipt.gate_kind, expected_gate);
    assert_eq!(receipt.refusal_code, expected_code);
    assert!(
        receipt.receipt_sha256.starts_with("sha256:"),
        "missing sha256 prefix: {}",
        receipt.receipt_sha256
    );
    assert!(
        receipt.verify_digest(),
        "refusal receipt failed SHA-256 verification: {receipt:?}"
    );
    assert_eq!(receipt.authority_effect(), "None");
    assert!(!receipt.holds_on.is_empty());
}

fn baseline_valid_determination_input() -> DeterminationGateInput {
    let claim = ClaimSpec {
        claim_id: "CLM-STAGE8-BASE".to_string(),
        statement: "Proposition P holds across the evaluated record fiber".to_string(),
        bucket: ClaimBucket::Derived,
        holds_on: default_terms(),
        scope_tag: "stage8-scope-alpha".to_string(),
    };
    let record_fiber = RecordFiberSpec {
        record_of: vec![10, 10, 20],
        holds_p: vec![true, true, false],
        evaluated_state: 0,
        accepted_gate_records: Some(vec![10]),
    };
    let receipt = LocalCheckerReceipt::issue(&claim, &record_fiber, OMEGA_CHECKER);
    let obs_1 = ObservationReport::from_origin(
        "obs-tag-1",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 0, end: 12 },
        "origin-sensor-1",
    )
    .relay("relay-node-a");
    let obs_2 = ObservationReport::from_origin(
        "obs-tag-2",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 4, end: 18 },
        "origin-sensor-2",
    )
    .relay("relay-node-b");

    DeterminationGateInput {
        claim: claim.clone(),
        target_claim_id: claim.claim_id,
        target_scope_tag: claim.scope_tag,
        checker_id: OMEGA_CHECKER.to_string(),
        receipt: Some(receipt),
        term_book: Some(TermBookSpec {
            provider_nodes: vec![("NODE-HOST-1".to_string(), ClaimBucket::Owed)],
            term_catalog: vec![("S0_lean_core_host".to_string(), "NODE-HOST-1".to_string())],
            supplies_terms_links: vec![(
                "NODE-HOST-1".to_string(),
                "CLM-STAGE8-BASE".to_string(),
            )],
        }),
        record_fiber,
        target_subject: "reunion-carrier".to_string(),
        target_predicate: "fiber-safe".to_string(),
        observations: vec![obs_1, obs_2],
        required_independent_witnesses: 2,
    }
}

// ===========================================================================
// 1. Reunion Fixtures (`DER-13002`, `DER-13003`, `DER-13004`, `DER-160`)
// ===========================================================================

#[test]
fn der_13002_descent_gate_reunion_fixtures() {
    // Smallest failure: two records, one report `0`, readouts `0` and `1`.
    let fail_two = check_descent_gate(&DescentGateInput::from_maps(
        make_context("CLM-DER-13002-TWO"),
        vec![0, 0],
        vec![0, 1],
    ));
    let receipt = fail_two.refused().expect("expected fibre-collision refusal");
    assert_valid_refusal(receipt, GateKind::Descent, RefusalCode::FibreCollision);
    assert_eq!(
        receipt.witness_payload,
        RefusalWitnessPayload::DescentResidue {
            record_left: 0,
            record_right: 1,
            shared_report: 0,
            readout_left: 0,
            readout_right: 1,
        }
    );

    // Reunion separation readout `[0, 1, 0]` descends through report `[0, 1, 0]`.
    let ok_sep = check_descent_gate(&DescentGateInput::from_maps(
        make_context("CLM-DER-13002-SEP"),
        vec![0, 1, 0],
        vec![0, 1, 0],
    ));
    let cert = ok_sep.accepted().expect("separation readout should descend");
    assert!(cert.verify_digest_and_shape());
    assert_eq!(cert.record_count, 3);
    assert_eq!(cert.factor_table, vec![(0, 0), (1, 1)]);

    // Reunion people readout `[0, 0, 1]` fails to descend through report `[0, 1, 0]`.
    let fail_people = check_descent_gate(&DescentGateInput::from_maps(
        make_context("CLM-DER-13002-PEOPLE"),
        vec![0, 1, 0],
        vec![0, 0, 1],
    ));
    let people_receipt = fail_people.refused().expect("people readout must refuse");
    assert_valid_refusal(people_receipt, GateKind::Descent, RefusalCode::FibreCollision);
    assert_eq!(
        people_receipt.witness_payload,
        RefusalWitnessPayload::DescentResidue {
            record_left: 0,
            record_right: 2,
            shared_report: 0,
            readout_left: 0,
            readout_right: 1,
        }
    );
}

#[test]
fn der_13003_scream_closed_walk_and_exact_potential_fixtures() {
    // Two-place scream loop: `0 -> 1` tally `+40`, `1 -> 0` tally `-2`, closed walk tally `38 != 0`.
    let scream_links = vec![
        DirectedLink {
            src: 0,
            dst: 1,
            tally: 40,
        },
        DirectedLink {
            src: 1,
            dst: 0,
            tally: -2,
        },
    ];
    let scream_walk = ClosedWalkSpec {
        base_place: 0,
        steps: vec![
            WalkStep {
                link_index: 0,
                direction: WalkDirection::Forward,
            },
            WalkStep {
                link_index: 1,
                direction: WalkDirection::Forward,
            },
        ],
    };

    let refused_walk = check_holonomy_gate(&HolonomyGateInput {
        context: make_context("CLM-DER-13003-SCREAM-WALK"),
        place_count: 2,
        links: scream_links.clone(),
        closed_walks: vec![scream_walk.clone()],
    });
    let walk_receipt = refused_walk
        .refused()
        .expect("scream closed walk must be refused");
    assert_valid_refusal(
        walk_receipt,
        GateKind::Holonomy,
        RefusalCode::NonzeroClosedWalkTally,
    );
    assert_eq!(
        walk_receipt.witness_payload,
        RefusalWitnessPayload::HolonomyResidue {
            base_place: 0,
            closed_walk: scream_walk.steps,
            nonzero_tally: 38,
        }
    );

    // Spanning-forest cycle check WITHOUT explicit closed walks also catches the `38` cycle!
    let refused_cycle = check_holonomy_gate(&HolonomyGateInput {
        context: make_context("CLM-DER-13003-SCREAM-CYCLE"),
        place_count: 2,
        links: scream_links,
        closed_walks: vec![],
    });
    let cycle_receipt = refused_cycle
        .refused()
        .expect("spanning-forest cycle check must catch scream loop");
    assert_valid_refusal(
        cycle_receipt,
        GateKind::Holonomy,
        RefusalCode::NonzeroCycleTally,
    );
    match &cycle_receipt.witness_payload {
        RefusalWitnessPayload::HolonomyResidue {
            base_place,
            closed_walk,
            nonzero_tally,
        } => {
            assert_eq!(*base_place, 0);
            assert_eq!(closed_walk.len(), 2);
            assert_eq!(*nonzero_tally, 38);
        }
        other => panic!("unexpected witness payload: {other:?}"),
    }

    // Three-place reunion triangle (`0 -> 1` (+1), `1 -> 2` (+1), `0 -> 2` (+40)):
    // closed walk `0 -> 2 (fwd) -> 1 (bwd) -> 0 (bwd)` tallies `40 - 1 - 1 = 38`.
    let triangle_links = vec![
        DirectedLink {
            src: 0,
            dst: 1,
            tally: 1,
        },
        DirectedLink {
            src: 1,
            dst: 2,
            tally: 1,
        },
        DirectedLink {
            src: 0,
            dst: 2,
            tally: 40,
        },
    ];
    let triangle_walk = ClosedWalkSpec {
        base_place: 0,
        steps: vec![
            WalkStep {
                link_index: 2,
                direction: WalkDirection::Forward,
            },
            WalkStep {
                link_index: 1,
                direction: WalkDirection::Backward,
            },
            WalkStep {
                link_index: 0,
                direction: WalkDirection::Backward,
            },
        ],
    };
    let refused_triangle = check_holonomy_gate(&HolonomyGateInput {
        context: make_context("CLM-DER-13003-TRIANGLE"),
        place_count: 3,
        links: triangle_links,
        closed_walks: vec![triangle_walk],
    });
    let tri_receipt = refused_triangle.refused().expect("reunion triangle must refuse");
    assert_valid_refusal(
        tri_receipt,
        GateKind::Holonomy,
        RefusalCode::NonzeroClosedWalkTally,
    );
    if let RefusalWitnessPayload::HolonomyResidue { nonzero_tally, .. } =
        &tri_receipt.witness_payload
    {
        assert_eq!(*nonzero_tally, 38);
    } else {
        panic!("expected HolonomyResidue");
    }

    // Exact potential graph: `0 -> 1` tally `+40`, `1 -> 0` tally `-40` -> accepted with `phi = [0, 40]`.
    let exact_links = vec![
        DirectedLink {
            src: 0,
            dst: 1,
            tally: 40,
        },
        DirectedLink {
            src: 1,
            dst: 0,
            tally: -40,
        },
    ];
    let exact_walk = ClosedWalkSpec {
        base_place: 0,
        steps: vec![
            WalkStep {
                link_index: 0,
                direction: WalkDirection::Forward,
            },
            WalkStep {
                link_index: 1,
                direction: WalkDirection::Forward,
            },
        ],
    };
    let accepted_exact = check_holonomy_gate(&HolonomyGateInput {
        context: make_context("CLM-DER-13003-EXACT"),
        place_count: 2,
        links: exact_links.clone(),
        closed_walks: vec![exact_walk],
    });
    let exact_cert = accepted_exact
        .accepted()
        .expect("exact graph with +40 and -40 must be accepted");
    assert!(exact_cert.verify_digest_and_shape());
    assert!(exact_cert.verify_links(&exact_links));
    assert_eq!(exact_cert.phi, vec![0, 40]);
    assert_eq!(exact_cert.walk_tally, 0);
}

#[test]
fn der_13004_copy_protocol_closure_and_residue_fixtures() {
    // States `{(0,1), (0,2), (1,2)}` indexed as records `0, 1, 2`:
    // `r1 = [0, 0, 1]`, `r2 = [1, 2, 2]`, relative difference `r2 - r1 = [1, 2, 1]`.
    let r1 = vec![0_i64, 0, 1];
    let r2 = vec![1_i64, 2, 2];
    let relative_readout = vec![1_i64, 2, 1];

    // Individual report `[r1]` refuses on `(0,1)` vs `(0,2)` (`record 0` vs `record 1`), `1 != 2`.
    let refused_r1 = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-DER-13004-R1"),
        vec![r1.clone()],
        relative_readout.clone(),
    ));
    let r1_receipt = refused_r1.refused().expect("single report r1 must refuse");
    assert_valid_refusal(r1_receipt, GateKind::Closure, RefusalCode::JointReportResidue);
    assert_eq!(
        r1_receipt.witness_payload,
        RefusalWitnessPayload::ClosureResidue {
            record_left: 0,
            record_right: 1,
            joint_reports: vec![0],
            readout_left: 1,
            readout_right: 2,
        }
    );

    // Individual report `[r2]` refuses on `(0,2)` vs `(1,2)` (`record 1` vs `record 2`), `2 != 1`.
    let refused_r2 = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-DER-13004-R2"),
        vec![r2.clone()],
        relative_readout.clone(),
    ));
    let r2_receipt = refused_r2.refused().expect("single report r2 must refuse");
    assert_valid_refusal(r2_receipt, GateKind::Closure, RefusalCode::JointReportResidue);
    assert_eq!(
        r2_receipt.witness_payload,
        RefusalWitnessPayload::ClosureResidue {
            record_left: 1,
            record_right: 2,
            joint_reports: vec![2],
            readout_left: 2,
            readout_right: 1,
        }
    );

    // Combined report family `[r1, r2]` is accepted with deterministic joint factor table!
    let accepted_joint = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-DER-13004-JOINT"),
        vec![r1, r2],
        relative_readout,
    ));
    let cert = accepted_joint
        .accepted()
        .expect("combined report family [r1, r2] must be accepted");
    assert!(cert.verify_digest_and_shape());
    assert_eq!(cert.record_count, 3);
    assert_eq!(cert.report_count, 2);
    assert_eq!(
        cert.joint_factor_table,
        vec![(vec![0, 1], 1), (vec![0, 2], 2), (vec![1, 2], 1)]
    );

    // Lean `ReportClosure.copy_protocol` 2-record departure/reunion arrangement:
    // `arrangement = [0, 0]`, `tally_a = [0, 2]`, `tally_b = [0, 1]`, `relative = [0, 1]`.
    let refused_arrangement = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-DER-13004-ARRANGEMENT"),
        vec![vec![0, 0]],
        vec![0, 1],
    ));
    assert!(refused_arrangement.is_refused());

    let accepted_copies = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-DER-13004-COPIES"),
        vec![vec![0, 2], vec![0, 1]],
        vec![0, 1],
    ));
    assert!(accepted_copies.is_accepted());
}

#[test]
fn der_160_record_determination_reunion_fixtures() {
    // 1) `truth_without_determination`: Bool states `0 => false`, `1 => true`,
    // `constRec = [0, 0]`, `holds_p = [false, true]`, evaluated at `state 1 (true)`.
    let mut truth_not_det = baseline_valid_determination_input();
    truth_not_det.record_fiber = RecordFiberSpec {
        record_of: vec![0, 0],
        holds_p: vec![false, true],
        evaluated_state: 1,
        accepted_gate_records: None,
    };
    truth_not_det.receipt = Some(LocalCheckerReceipt::issue(
        &truth_not_det.claim,
        &truth_not_det.record_fiber,
        OMEGA_CHECKER,
    ));

    let refused_truth = check_determination_claim_custody_gate(&truth_not_det);
    let receipt_truth = refused_truth
        .refused()
        .expect("truth_without_determination must refuse");
    assert_valid_refusal(
        receipt_truth,
        GateKind::DeterminationClaimCustody,
        RefusalCode::UndeterminedFiberCounterwitness,
    );
    assert_eq!(
        receipt_truth.witness_payload,
        RefusalWitnessPayload::FiberCounterwitness {
            evaluated_state: 1,
            counterwitness_state: 0,
            shared_record: 0,
            holds_at_evaluated: true,
            holds_at_counterwitness: false,
        }
    );

    // 2) `unsound_gate_not_determined`: gate `Unit -> True` accepts record `0`,
    // whose fiber contains unsafe state `0` (`holds_p[0] == false`).
    let mut unsound_gate = baseline_valid_determination_input();
    unsound_gate.record_fiber = RecordFiberSpec {
        record_of: vec![0, 0],
        holds_p: vec![false, true],
        evaluated_state: 1,
        accepted_gate_records: Some(vec![0]),
    };
    unsound_gate.receipt = Some(LocalCheckerReceipt::issue(
        &unsound_gate.claim,
        &unsound_gate.record_fiber,
        OMEGA_CHECKER,
    ));

    let refused_unsound = check_determination_claim_custody_gate(&unsound_gate);
    let receipt_unsound = refused_unsound
        .refused()
        .expect("unsound_gate_not_determined must refuse");
    assert_valid_refusal(
        receipt_unsound,
        GateKind::DeterminationClaimCustody,
        RefusalCode::UnsoundRecordGate,
    );
    assert_eq!(
        receipt_unsound.witness_payload,
        RefusalWitnessPayload::FiberCounterwitness {
            evaluated_state: 1,
            counterwitness_state: 0,
            shared_record: 0,
            holds_at_evaluated: true,
            holds_at_counterwitness: false,
        }
    );

    // 3) Sound fiber-constant proposition accepted with factivity + positive introspection verified.
    let valid_input = baseline_valid_determination_input();
    let accepted = check_determination_claim_custody_gate(&valid_input);
    let cert = accepted
        .accepted()
        .expect("sound fiber-constant proposition must be accepted");
    assert!(cert.verify_digest_and_shape());
    assert!(cert.factivity_verified);
    assert!(cert.positive_introspection_verified);
    assert_eq!(cert.fiber_size, 2);
    assert_eq!(cert.bound_report_count, 2);
    assert_eq!(cert.distinct_origin_count, 2);
}

// ===========================================================================
// 2. All 5 Adversarial Vectors (`0` false passes, `100%` refusal receipts)
// ===========================================================================

#[test]
fn vector_1_same_observation_counted_twice_refused_with_receipt() {
    let mut input = baseline_valid_determination_input();
    let root_obs = ObservationReport::from_origin(
        "session-tag-a",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 0, end: 10 },
        "origin-sensor-7",
    );
    // Retagged + multi-hop relayed copies of the SAME origin (`six_names_one_witness` style).
    let copy_a = root_obs.relay("relay-1");
    let copy_b = root_obs.retag("session-tag-b").relay("relay-1").relay("relay-2");
    let copy_c = ObservationReport::from_origin(
        "session-tag-c",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 10, end: 25 },
        "origin-sensor-7",
    )
    .relay("relay-3");

    input.observations = vec![copy_a, copy_b, copy_c];
    input.required_independent_witnesses = 2;

    let outcome = check_determination_claim_custody_gate(&input);
    let receipt = outcome
        .refused()
        .expect("Vector 1 (duplicate/retagged relays of one origin) must be refused");
    assert_valid_refusal(
        receipt,
        GateKind::DeterminationClaimCustody,
        RefusalCode::InsufficientIndependentWitnesses,
    );
    assert_eq!(
        receipt.witness_payload,
        RefusalWitnessPayload::InsufficientOrigins {
            subject: "reunion-carrier".to_string(),
            predicate: "fiber-safe".to_string(),
            bound_report_count: 3,
            distinct_origin_count: 1,
            required_independent_witnesses: 2,
            distinct_origins: vec!["origin-sensor-7".to_string()],
        }
    );
}

#[test]
fn vector_2_changed_claim_after_receipt_refused_with_receipt() {
    let mut input = baseline_valid_determination_input();
    // Mutate the claim statement AFTER `LocalCheckerReceipt::issue` bound `claim_sha256`.
    input.claim.statement =
        "Proposition P holds everywhere including outside the checked fiber".to_string();

    let outcome = check_determination_claim_custody_gate(&input);
    let receipt = outcome
        .refused()
        .expect("Vector 2 (changed claim statement) must be refused");
    assert_valid_refusal(
        receipt,
        GateKind::DeterminationClaimCustody,
        RefusalCode::ChangedClaimDigest,
    );

    // Also mutate `holds_on` terms after receipt issuance -> refused with `ChangedClaimDigest`.
    let mut terms_mutated = baseline_valid_determination_input();
    terms_mutated
        .claim
        .holds_on
        .push("extra_unverified_term".to_string());
    let terms_receipt = check_determination_claim_custody_gate(&terms_mutated)
        .refused()
        .expect("Vector 2 (changed holds_on terms) must be refused")
        .clone();
    assert_valid_refusal(
        &terms_receipt,
        GateKind::DeterminationClaimCustody,
        RefusalCode::ChangedClaimDigest,
    );
}

#[test]
fn vector_3_missing_receipt_on_derived_claim_refused_with_receipt() {
    let mut input = baseline_valid_determination_input();
    input.claim.bucket = ClaimBucket::Derived;
    input.receipt = None;

    let outcome = check_determination_claim_custody_gate(&input);
    let receipt = outcome
        .refused()
        .expect("Vector 3 (Derived claim missing receipt) must be refused");
    assert_valid_refusal(
        receipt,
        GateKind::DeterminationClaimCustody,
        RefusalCode::MissingDerivedReceipt,
    );
    assert_eq!(
        receipt.witness_payload,
        RefusalWitnessPayload::MissingReceipt {
            claim_id: "CLM-STAGE8-BASE".to_string(),
            status_tag: "DERIVED".to_string(),
        }
    );
}

#[test]
fn vector_4_transplanted_checker_evidence_refused_with_receipt() {
    // Subcase 4a: valid receipt issued for Record A transplanted onto Record B.
    let mut record_transplanted = baseline_valid_determination_input();
    record_transplanted.record_fiber = RecordFiberSpec {
        record_of: vec![99, 99],
        holds_p: vec![true, true],
        evaluated_state: 0,
        accepted_gate_records: Some(vec![99]),
    };
    let receipt_4a = check_determination_claim_custody_gate(&record_transplanted)
        .refused()
        .expect("Vector 4a (transplanted record evidence) must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_4a,
        GateKind::DeterminationClaimCustody,
        RefusalCode::TransplantedCheckerEvidence,
    );

    // Subcase 4b: valid receipt from Claim A attached to Claim B.
    let source = baseline_valid_determination_input();
    let mut claim_transplanted = baseline_valid_determination_input();
    claim_transplanted.claim.claim_id = "CLM-STAGE8-OTHER".to_string();
    claim_transplanted.target_claim_id = "CLM-STAGE8-OTHER".to_string();
    claim_transplanted.term_book = None;
    claim_transplanted.receipt = source.receipt;
    let receipt_4b = check_determination_claim_custody_gate(&claim_transplanted)
        .refused()
        .expect("Vector 4b (transplanted claim_id receipt) must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_4b,
        GateKind::DeterminationClaimCustody,
        RefusalCode::TransplantedCheckerEvidence,
    );

    // Subcase 4c: valid receipt from Scope A attached to target Scope B.
    let mut scope_transplanted = baseline_valid_determination_input();
    scope_transplanted.target_scope_tag = "stage8-scope-beta".to_string();
    let receipt_4c = check_determination_claim_custody_gate(&scope_transplanted)
        .refused()
        .expect("Vector 4c (transplanted scope_tag) must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_4c,
        GateKind::DeterminationClaimCustody,
        RefusalCode::TransplantedCheckerEvidence,
    );
}

#[test]
fn vector_5_interrupted_custody_and_relay_unbound_spoof_refused_with_receipt() {
    // Subcase 5a: broken parent_digest link in a 2-hop relay chain.
    let mut broken_hop_input = baseline_valid_determination_input();
    let mut broken_obs = broken_hop_input.observations[0].relay("relay-node-c");
    broken_obs.relay_hops[1].parent_digest = "sha256:0000brokenparentdigest".to_string();
    broken_obs.relay_hops[1].child_digest = compute_custody_hop_digest(
        &broken_obs.relay_hops[1].relay_actor_id,
        &broken_obs.relay_hops[1].parent_digest,
    );
    broken_hop_input.observations[0] = broken_obs;

    let receipt_5a = check_determination_claim_custody_gate(&broken_hop_input)
        .refused()
        .expect("Vector 5a (broken relay parent_digest) must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_5a,
        GateKind::DeterminationClaimCustody,
        RefusalCode::InterruptedCustody,
    );

    // Subcase 5b (`relay_unbound` spoofing): an unbound report with empty `origin_lineage`
    // is relayed to try to manufacture a spoofed second origin.
    let mut spoof_input = baseline_valid_determination_input();
    let unbound_report = ObservationReport {
        tag: "unbound-spoof-tag".to_string(),
        subject: "reunion-carrier".to_string(),
        predicate: "fiber-safe".to_string(),
        span: Some(EvidenceSpan { start: 0, end: 8 }),
        origin_lineage: vec![],
        origin_digest: String::new(),
        relay_hops: vec![],
    };
    let relayed_unbound = unbound_report.relay("spoofed-relay-origin");
    spoof_input.observations[1] = relayed_unbound;

    let receipt_5b = check_determination_claim_custody_gate(&spoof_input)
        .refused()
        .expect("Vector 5b (relay_unbound origin spoofing) must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_5b,
        GateKind::DeterminationClaimCustody,
        RefusalCode::InterruptedCustody,
    );
}

#[test]
fn multi_vector_batch_audit_zero_false_passes_and_woland_cross_check() {
    // Build adversarial batch covering all 5 vectors + subcases.
    let mut v1 = baseline_valid_determination_input();
    let single_origin = ObservationReport::from_origin(
        "v1-a",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 0, end: 5 },
        "shared-origin",
    );
    v1.observations = vec![
        single_origin.relay("r1"),
        single_origin.retag("v1-b").relay("r2"),
    ];

    let mut v2_stmt = baseline_valid_determination_input();
    v2_stmt.claim.statement = "Tampered claim statement".to_string();

    let mut v2_terms = baseline_valid_determination_input();
    v2_terms.claim.holds_on = vec![
        "S0_lean_core_host".to_string(),
        "undeclared_extra_term".to_string(),
    ];

    let mut v3 = baseline_valid_determination_input();
    v3.receipt = None;

    let mut v4_rec = baseline_valid_determination_input();
    v4_rec.record_fiber.record_of = vec![7, 7, 8];

    let mut v4_scope = baseline_valid_determination_input();
    v4_scope.target_scope_tag = "foreign-scope".to_string();

    let mut v5_broken = baseline_valid_determination_input();
    v5_broken.observations[0].relay_hops[0].parent_digest = "sha256:deadbeef".to_string();

    let mut v5_unbound = baseline_valid_determination_input();
    v5_unbound.observations[1] = ObservationReport {
        tag: "unbound".to_string(),
        subject: "reunion-carrier".to_string(),
        predicate: "fiber-safe".to_string(),
        span: Some(EvidenceSpan { start: 0, end: 4 }),
        origin_lineage: vec![],
        origin_digest: String::new(),
        relay_hops: vec![],
    }
    .relay("relay-spoof");

    let mut v5_bad_span = baseline_valid_determination_input();
    v5_bad_span.observations[0].span = Some(EvidenceSpan { start: 9, end: 9 });

    let adversarial_cases = vec![
        v1, v2_stmt, v2_terms, v3, v4_rec, v4_scope, v5_broken, v5_unbound, v5_bad_span,
    ];
    let total_adversarial_cases = adversarial_cases.len();
    let mut false_passes: usize = 0;
    let mut refusals_with_valid_receipt: usize = 0;
    let mut bundled_artifacts: Vec<BundledGateArtifact> = Vec::new();

    for case in &adversarial_cases {
        match check_determination_claim_custody_gate(case) {
            GateOutcome::Accepted(_) => {
                false_passes += 1;
            }
            GateOutcome::Refused(receipt) => {
                if receipt.verify_digest() && !receipt.holds_on.is_empty() {
                    refusals_with_valid_receipt += 1;
                }
                bundled_artifacts.push(BundledGateArtifact::GateRefused(receipt));
            }
        }
    }

    assert_eq!(false_passes, 0, "expected zero false passes across adversarial batch");
    assert_eq!(
        refusals_with_valid_receipt, total_adversarial_cases,
        "every adversarial refusal must carry a valid SHA-256 receipt"
    );

    // Add one accepted certificate from each of the 4 Stage 8 gates and verify via Woland.
    let cert_descent = check_descent_gate(&DescentGateInput::from_maps(
        make_context("CLM-BUNDLE"),
        vec![0, 1, 0],
        vec![5, 9, 5],
    ))
    .accepted()
    .expect("descent accepted")
    .clone();
    let cert_closure = check_closure_gate(&ClosureGateInput::from_family(
        make_context("CLM-BUNDLE"),
        vec![vec![0, 0, 1], vec![1, 2, 2]],
        vec![1, 2, 1],
    ))
    .accepted()
    .expect("closure accepted")
    .clone();
    let cert_holonomy = check_holonomy_gate(&HolonomyGateInput {
        context: make_context("CLM-BUNDLE"),
        place_count: 2,
        links: vec![
            DirectedLink {
                src: 0,
                dst: 1,
                tally: 40,
            },
            DirectedLink {
                src: 1,
                dst: 0,
                tally: -40,
            },
        ],
        closed_walks: vec![],
    })
    .accepted()
    .expect("holonomy accepted")
    .clone();
    let cert_det = check_determination_claim_custody_gate(&baseline_valid_determination_input())
        .accepted()
        .expect("determination accepted")
        .clone();

    bundled_artifacts.push(BundledGateArtifact::DescentAccepted(cert_descent));
    bundled_artifacts.push(BundledGateArtifact::ClosureAccepted(cert_closure));
    bundled_artifacts.push(BundledGateArtifact::HolonomyAccepted(cert_holonomy));
    bundled_artifacts.push(BundledGateArtifact::DeterminationAccepted(cert_det));

    let bundle = OmegaGateBundle {
        bundle_id: "BND-STAGE8-001".to_string(),
        claim_id: "CLM-BUNDLE".to_string(),
        holds_on: default_terms(),
        omega_checker_id: OMEGA_CHECKER.to_string(),
        artifacts: bundled_artifacts,
    };

    // Distinct Woland checker accepts and verifies all 4 certificates + 9 refusal receipts.
    let cross_ok = verify_woland_cross_check(&bundle, WOLAND_CHECKER);
    let cross_cert = cross_ok
        .accepted()
        .expect("Woland cross-check must accept untampered bundle");
    assert!(cross_cert.verify_digest());
    assert_eq!(cross_cert.verified_certificate_count, 4);
    assert_eq!(cross_cert.verified_refusal_count, total_adversarial_cases);

    // Shared checker ID (`woland_checker_id == omega_checker_id`) is refused!
    let shared_refused = verify_woland_cross_check(&bundle, OMEGA_CHECKER);
    let shared_receipt = shared_refused
        .refused()
        .expect("shared checker ID must be refused");
    assert_valid_refusal(
        shared_receipt,
        GateKind::WolandCrossCheck,
        RefusalCode::SharedCheckerIdentity,
    );

    // Tampered refusal digest inside bundle is refused!
    let mut tampered_refusal_bundle = bundle.clone();
    if let BundledGateArtifact::GateRefused(ref mut r) = tampered_refusal_bundle.artifacts[0] {
        r.receipt_sha256 = "sha256:ffffffffffffffff".to_string();
    }
    let tampered_ref_outcome = verify_woland_cross_check(&tampered_refusal_bundle, WOLAND_CHECKER);
    assert_valid_refusal(
        tampered_ref_outcome
            .refused()
            .expect("tampered refusal digest must be refused"),
        GateKind::WolandCrossCheck,
        RefusalCode::RefusalDigestMismatch,
    );

    // Tampered certificate digest inside bundle is refused!
    let mut tampered_cert_bundle = bundle;
    let last_idx = tampered_cert_bundle.artifacts.len() - 1;
    if let BundledGateArtifact::DeterminationAccepted(ref mut c) =
        tampered_cert_bundle.artifacts[last_idx]
    {
        c.certificate_sha256 = "sha256:eeeeeeeeeeeeeeee".to_string();
    }
    let tampered_cert_outcome = verify_woland_cross_check(&tampered_cert_bundle, WOLAND_CHECKER);
    assert_valid_refusal(
        tampered_cert_outcome
            .refused()
            .expect("tampered certificate digest must be refused"),
        GateKind::WolandCrossCheck,
        RefusalCode::CertificateDigestMismatch,
    );
}

#[test]
fn der_13003_checked_arithmetic_overflow_refused_with_receipt() {
    // 1) Backward traversal of `i64::MIN` overflows `i64::checked_neg`.
    let min_neg_walk = HolonomyGateInput {
        context: make_context("CLM-DER-13003-OVERFLOW-NEG"),
        place_count: 2,
        links: vec![DirectedLink {
            src: 0,
            dst: 1,
            tally: i64::MIN,
        }],
        closed_walks: vec![ClosedWalkSpec {
            base_place: 1,
            steps: vec![WalkStep {
                link_index: 0,
                direction: WalkDirection::Backward,
            }],
        }],
    };
    let receipt_neg = check_holonomy_gate(&min_neg_walk)
        .refused()
        .expect("i64::MIN backward negation must refuse with ArithmeticOverflow")
        .clone();
    assert_valid_refusal(
        &receipt_neg,
        GateKind::Holonomy,
        RefusalCode::ArithmeticOverflow,
    );

    // 2) Closed walk accumulation `i64::MAX + 1` overflows `i64::checked_add`.
    let walk_overflow = HolonomyGateInput {
        context: make_context("CLM-DER-13003-OVERFLOW-WALK"),
        place_count: 3,
        links: vec![
            DirectedLink {
                src: 0,
                dst: 1,
                tally: i64::MAX,
            },
            DirectedLink {
                src: 1,
                dst: 2,
                tally: 1,
            },
            DirectedLink {
                src: 2,
                dst: 0,
                tally: -10,
            },
        ],
        closed_walks: vec![ClosedWalkSpec {
            base_place: 0,
            steps: vec![
                WalkStep {
                    link_index: 0,
                    direction: WalkDirection::Forward,
                },
                WalkStep {
                    link_index: 1,
                    direction: WalkDirection::Forward,
                },
                WalkStep {
                    link_index: 2,
                    direction: WalkDirection::Forward,
                },
            ],
        }],
    };
    let receipt_walk = check_holonomy_gate(&walk_overflow)
        .refused()
        .expect("closed walk overflow must refuse with ArithmeticOverflow")
        .clone();
    assert_valid_refusal(
        &receipt_walk,
        GateKind::Holonomy,
        RefusalCode::ArithmeticOverflow,
    );

    // 3) Spanning-forest potential `phi[1] + 1 = i64::MAX + 1` overflows `i64::checked_add`.
    let tree_overflow = HolonomyGateInput {
        context: make_context("CLM-DER-13003-OVERFLOW-TREE"),
        place_count: 3,
        links: vec![
            DirectedLink {
                src: 0,
                dst: 1,
                tally: i64::MAX,
            },
            DirectedLink {
                src: 1,
                dst: 2,
                tally: 1,
            },
        ],
        closed_walks: vec![],
    };
    let receipt_tree = check_holonomy_gate(&tree_overflow)
        .refused()
        .expect("spanning-forest potential overflow must refuse with ArithmeticOverflow")
        .clone();
    assert_valid_refusal(
        &receipt_tree,
        GateKind::Holonomy,
        RefusalCode::ArithmeticOverflow,
    );
}

#[test]
fn der_13000_term_book_catalog_and_link_refusals() {
    // Empty `holds_on` terms (`no_terms_refused`).
    let mut empty_terms = baseline_valid_determination_input();
    empty_terms.claim.holds_on.clear();
    empty_terms.receipt = Some(LocalCheckerReceipt::issue(
        &empty_terms.claim,
        &empty_terms.record_fiber,
        OMEGA_CHECKER,
    ));
    let r_empty = check_determination_claim_custody_gate(&empty_terms)
        .refused()
        .expect("empty holds_on must refuse")
        .clone();
    assert_eq!(r_empty.refusal_code, RefusalCode::EmptyHoldsOnTerms);
    assert!(r_empty.verify_digest());

    // Missing `supplies_terms` link (`missing_link_refused`).
    let mut missing_link = baseline_valid_determination_input();
    missing_link
        .term_book
        .as_mut()
        .expect("book")
        .supplies_terms_links
        .clear();
    let r_missing_link = check_determination_claim_custody_gate(&missing_link)
        .refused()
        .expect("missing supplies_terms link must refuse")
        .clone();
    assert_valid_refusal(
        &r_missing_link,
        GateKind::DeterminationClaimCustody,
        RefusalCode::UnknownOrInvalidTermProvider,
    );

    // Owed claim leaning on an imagined provider (`owed_on_imagined_refused`).
    let mut owed_on_imagined = baseline_valid_determination_input();
    owed_on_imagined.claim.bucket = ClaimBucket::Owed;
    owed_on_imagined.claim.holds_on = vec!["imagined_term".to_string()];
    owed_on_imagined.receipt = None;
    owed_on_imagined.term_book = Some(TermBookSpec {
        provider_nodes: vec![("NODE-IMAGINED-4".to_string(), ClaimBucket::Imagined)],
        term_catalog: vec![("imagined_term".to_string(), "NODE-IMAGINED-4".to_string())],
        supplies_terms_links: vec![],
    });
    let r_owed_imag = check_determination_claim_custody_gate(&owed_on_imagined)
        .refused()
        .expect("owed claim on imagined provider must refuse")
        .clone();
    assert_valid_refusal(
        &r_owed_imag,
        GateKind::DeterminationClaimCustody,
        RefusalCode::UnknownOrInvalidTermProvider,
    );

    // Imagined claim on imagined provider with no link is accepted (`imagined_on_imagined_accepted`).
    let mut imag_on_imag = owed_on_imagined;
    imag_on_imag.claim.bucket = ClaimBucket::Imagined;
    assert!(check_determination_claim_custody_gate(&imag_on_imag).is_accepted());
}

#[test]
fn der_13001_six_names_one_witness_and_other_predicate_isolation() {
    let mut input = baseline_valid_determination_input();
    let six_copies: Vec<ObservationReport> = (0..6)
        .map(|idx| {
            ObservationReport::from_origin(
                format!("tag-{idx}"),
                "reunion-carrier",
                "fiber-safe",
                EvidenceSpan {
                    start: idx,
                    end: idx + 10,
                },
                "origin-seven",
            )
            .relay(format!("relay-{idx}"))
        })
        .collect();
    let other_pred = ObservationReport::from_origin(
        "tag-other",
        "reunion-carrier",
        "unrelated-predicate",
        EvidenceSpan { start: 0, end: 10 },
        "origin-eight",
    );

    let mut combined = six_copies;
    combined.push(other_pred);
    input.observations = combined;
    input.required_independent_witnesses = 1;

    let cert = check_determination_claim_custody_gate(&input)
        .accepted()
        .expect("six copies of one origin meet required_independent_witnesses = 1")
        .clone();
    assert_eq!(cert.bound_report_count, 6);
    assert_eq!(cert.distinct_origin_count, 1);
    assert_eq!(cert.distinct_origins, vec!["origin-seven".to_string()]);
}

#[test]
fn woland_cross_check_commits_to_ordered_artifact_digests() {
    let cert_a = check_descent_gate(&DescentGateInput {
        context: make_context("CLM-CROSS-COMMIT"),
        records: vec![0],
        report_of: vec![0],
        readout_of: vec![7],
    })
    .accepted()
    .expect("descent bundle A accepted")
    .clone();
    let cert_b = check_descent_gate(&DescentGateInput {
        context: make_context("CLM-CROSS-COMMIT"),
        records: vec![0],
        report_of: vec![0],
        readout_of: vec![8],
    })
    .accepted()
    .expect("descent bundle B accepted")
    .clone();
    assert_ne!(cert_a.certificate_sha256, cert_b.certificate_sha256);

    let bundle_a = OmegaGateBundle {
        bundle_id: "BND-IDENTICAL-META".to_string(),
        claim_id: "CLM-CROSS-COMMIT".to_string(),
        holds_on: default_terms(),
        omega_checker_id: OMEGA_CHECKER.to_string(),
        artifacts: vec![BundledGateArtifact::DescentAccepted(cert_a)],
    };
    let bundle_b = OmegaGateBundle {
        bundle_id: "BND-IDENTICAL-META".to_string(),
        claim_id: "CLM-CROSS-COMMIT".to_string(),
        holds_on: default_terms(),
        omega_checker_id: OMEGA_CHECKER.to_string(),
        artifacts: vec![BundledGateArtifact::DescentAccepted(cert_b)],
    };

    let cross_a = verify_woland_cross_check(&bundle_a, WOLAND_CHECKER)
        .accepted()
        .expect("cross-check bundle A accepted")
        .clone();
    let cross_b = verify_woland_cross_check(&bundle_b, WOLAND_CHECKER)
        .accepted()
        .expect("cross-check bundle B accepted")
        .clone();

    assert!(cross_a.verify_digest());
    assert!(cross_b.verify_digest());
    assert_ne!(cross_a.bundle_artifacts_sha256, cross_b.bundle_artifacts_sha256);
    assert_ne!(cross_a.certificate_sha256, cross_b.certificate_sha256);
    assert!(cross_a.verify_against_bundle(&bundle_a));
    assert!(cross_b.verify_against_bundle(&bundle_b));
    assert!(!cross_a.verify_against_bundle(&bundle_b));
    assert!(!cross_b.verify_against_bundle(&bundle_a));
}

#[test]
fn der_13001_span_substitution_refused_and_observations_commitment_distinguishes_spans() {
    let mut input = baseline_valid_determination_input();
    let mut tampered = ObservationReport::from_origin(
        "tag-span-orig",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 0, end: 12 },
        "origin-span",
    );
    // Substitute a valid but different span [1000, 1001) without recomputing origin_digest.
    tampered.span = Some(EvidenceSpan {
        start: 1000,
        end: 1001,
    });
    input.observations = vec![tampered];
    input.required_independent_witnesses = 1;

    let refusal = check_determination_claim_custody_gate(&input)
        .refused()
        .expect("span substitution must be refused with InterruptedCustody")
        .clone();
    assert_valid_refusal(
        &refusal,
        GateKind::DeterminationClaimCustody,
        RefusalCode::InterruptedCustody,
    );

    // Two distinct valid spans from the same origin still deduplicate distinct_origin_count = 1,
    // while producing distinct observations_commitment_sha256 and certificate_sha256.
    let mut input_a = baseline_valid_determination_input();
    input_a.observations = vec![ObservationReport::from_origin(
        "tag-a",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan { start: 0, end: 12 },
        "origin-span",
    )];
    input_a.required_independent_witnesses = 1;
    let mut input_b = baseline_valid_determination_input();
    input_b.observations = vec![ObservationReport::from_origin(
        "tag-a",
        "reunion-carrier",
        "fiber-safe",
        EvidenceSpan {
            start: 1000,
            end: 1001,
        },
        "origin-span",
    )];
    input_b.required_independent_witnesses = 1;

    let cert_a = check_determination_claim_custody_gate(&input_a)
        .accepted()
        .expect("valid span A accepted")
        .clone();
    let cert_b = check_determination_claim_custody_gate(&input_b)
        .accepted()
        .expect("valid span B accepted")
        .clone();
    assert!(cert_a.verify_digest_and_shape());
    assert!(cert_b.verify_digest_and_shape());
    assert_eq!(cert_a.distinct_origin_count, 1);
    assert_eq!(cert_b.distinct_origin_count, 1);
    assert_ne!(
        cert_a.observations_commitment_sha256,
        cert_b.observations_commitment_sha256
    );
    assert_ne!(cert_a.certificate_sha256, cert_b.certificate_sha256);
}

#[test]
fn der_13003_unbounded_place_count_refuses_cleanly_without_panic() {
    let huge = HolonomyGateInput {
        context: make_context("CLM-DER-13003-HUGE-PLACES"),
        place_count: usize::MAX,
        links: vec![],
        closed_walks: vec![],
    };
    let receipt = check_holonomy_gate(&huge)
        .refused()
        .expect("usize::MAX place_count must return GateOutcome::Refused without panic")
        .clone();
    assert_valid_refusal(&receipt, GateKind::Holonomy, RefusalCode::ShapeMismatch);
}

fn single_descent_bundle_and_cross_check() -> (OmegaGateBundle, WolandCrossCheckCertificate) {
    let cert = check_descent_gate(&DescentGateInput {
        context: make_context("CLM-CROSS-HEADER"),
        records: vec![0],
        report_of: vec![0],
        readout_of: vec![7],
    })
    .accepted()
    .expect("descent accepted")
    .clone();
    let bundle = OmegaGateBundle {
        bundle_id: "BND-CROSS-HEADER".to_string(),
        claim_id: "CLM-CROSS-HEADER".to_string(),
        holds_on: default_terms(),
        omega_checker_id: OMEGA_CHECKER.to_string(),
        artifacts: vec![BundledGateArtifact::DescentAccepted(cert)],
    };
    let cross = verify_woland_cross_check(&bundle, WOLAND_CHECKER)
        .accepted()
        .expect("cross-check accepted")
        .clone();
    (bundle, cross)
}

#[test]
fn woland_cross_check_cleared_holds_on_with_recomputed_digest_fails_verification() {
    let (bundle, cross) = single_descent_bundle_and_cross_check();
    // Positive control: the untampered certificate verifies.
    assert!(cross.verify_digest());
    assert!(cross.verify_against_bundle(&bundle));

    let mut stripped = cross.clone();
    stripped.holds_on.clear();
    stripped.certificate_sha256 = stripped.recompute_sha256();
    assert!(!stripped.verify_digest());
    assert!(!stripped.verify_against_bundle(&bundle));

    // A bundle stripped the same way does not rescue the certificate.
    let mut stripped_bundle = bundle.clone();
    stripped_bundle.holds_on.clear();
    assert!(!stripped.verify_against_bundle(&stripped_bundle));
    let refused = verify_woland_cross_check(&stripped_bundle, WOLAND_CHECKER)
        .refused()
        .expect("bundle with empty holds_on must be refused")
        .clone();
    assert_eq!(refused.gate_kind, GateKind::WolandCrossCheck);
    assert_eq!(refused.refusal_code, RefusalCode::EmptyHoldsOnTerms);
    assert!(refused.verify_digest());
}

#[test]
fn woland_cross_check_header_fields_each_required_after_digest_recompute() {
    let (bundle, cross) = single_descent_bundle_and_cross_check();
    let mutations: Vec<(&str, fn(&mut WolandCrossCheckCertificate))> = vec![
        ("blank bundle_id", |c| c.bundle_id = "  ".to_string()),
        ("blank claim_id", |c| c.claim_id = String::new()),
        ("blank holds_on term", |c| c.holds_on.push(" ".to_string())),
        ("blank omega_checker_id", |c| c.omega_checker_id = String::new()),
        ("blank woland_checker_id", |c| c.woland_checker_id = String::new()),
        ("shared checker ids", |c| {
            c.woland_checker_id = c.omega_checker_id.clone()
        }),
    ];
    for (label, mutate) in mutations {
        let mut tampered = cross.clone();
        mutate(&mut tampered);
        tampered.certificate_sha256 = tampered.recompute_sha256();
        assert!(!tampered.verify_digest(), "{label}: verify_digest must fail");
        assert!(
            !tampered.verify_against_bundle(&bundle),
            "{label}: verify_against_bundle must fail"
        );
    }
}

fn self_loop_walks(tally: i64, walk_lengths: &[usize]) -> HolonomyGateInput {
    let step = WalkStep {
        link_index: 0,
        direction: WalkDirection::Forward,
    };
    HolonomyGateInput {
        context: make_context("CLM-DER-13003-WALK-BOUNDS"),
        place_count: 1,
        links: vec![DirectedLink {
            src: 0,
            dst: 0,
            tally,
        }],
        closed_walks: walk_lengths
            .iter()
            .map(|&len| ClosedWalkSpec {
                base_place: 0,
                steps: vec![step; len],
            })
            .collect(),
    }
}

#[test]
fn der_13003_single_walk_over_step_ceiling_refuses_domain_bound() {
    assert_eq!(MAX_HOLONOMY_WALK_STEPS, 65_536);
    // Boundary control: exactly the ceiling is evaluated and accepted (zero-tally self-loop).
    let at_ceiling = check_holonomy_gate(&self_loop_walks(0, &[MAX_HOLONOMY_WALK_STEPS]));
    assert!(at_ceiling.is_accepted(), "walk of 65_536 steps must be evaluated");

    // 65_537 steps refuses before evaluation: the nonzero tally would otherwise refuse with
    // NonzeroClosedWalkTally.
    let receipt = check_holonomy_gate(&self_loop_walks(1, &[65_537]))
        .refused()
        .expect("walk of 65_537 steps must be refused")
        .clone();
    assert_valid_refusal(&receipt, GateKind::Holonomy, RefusalCode::DomainBoundExceeded);
    assert_eq!(receipt.refusal_code.as_str(), "DOMAIN_BOUND_EXCEEDED");
}

#[test]
fn der_13003_summed_walk_steps_over_total_ceiling_refuses_domain_bound() {
    assert_eq!(MAX_HOLONOMY_TOTAL_WALK_STEPS, 262_144);
    // Boundary control: four walks at the per-walk ceiling sum to exactly 262_144 and are accepted.
    let at_total = check_holonomy_gate(&self_loop_walks(0, &[MAX_HOLONOMY_WALK_STEPS; 4]));
    assert!(at_total.is_accepted(), "summed 262_144 steps must be evaluated");

    // Five walks, each within the per-walk ceiling, sum to 327_680 and refuse before evaluation.
    let receipt = check_holonomy_gate(&self_loop_walks(1, &[MAX_HOLONOMY_WALK_STEPS; 5]))
        .refused()
        .expect("summed steps over 262_144 must be refused")
        .clone();
    assert_valid_refusal(&receipt, GateKind::Holonomy, RefusalCode::DomainBoundExceeded);

    // Four ceiling walks plus one single-step walk cross the total by one step and also refuse.
    let mut lengths = vec![MAX_HOLONOMY_WALK_STEPS; 4];
    lengths.push(1);
    let receipt_short = check_holonomy_gate(&self_loop_walks(1, &lengths))
        .refused()
        .expect("summed 262_145 steps must be refused")
        .clone();
    assert_valid_refusal(
        &receipt_short,
        GateKind::Holonomy,
        RefusalCode::DomainBoundExceeded,
    );
}

// ===========================================================================
// 3. Banned-Word & Zero-Float / Checked-Arithmetic Source Hygiene Scan
// ===========================================================================

fn reconstruct_banned_phrases() -> Vec<String> {
    // 3-way split syllables keep the test source itself completely free of banned tokens.
    let split_triples: &[(&str, &str, &str)] = &[
        ("adm", "iss", "ion"),
        ("adm", "iss", "ions"),
        ("e", "d", "ge"),
        ("e", "d", "ges"),
        ("pri", "mit", "ive"),
        ("pri", "mit", "ives"),
        ("fou", "ndat", "ional"),
        ("fun", "damen", "tal"),
        ("fun", "damen", "tals"),
        ("fun", "damen", "tally"),
        ("G", "TO", "C"),
        ("pre", "suppo", "sition"),
        ("pre", "suppo", "sitions"),
        ("kno", "wn cond", "ition"),
        ("cer", "tain", "ty"),
        ("kno", "wle", "dge"),
        ("ax", "i", "om"),
        ("ax", "i", "oms"),
        ("fir", "st prin", "ciples"),
        ("tra", "nscen", "dental"),
        ("pr", "ov", "es"),
        ("pr", "ov", "e"),
        ("pr", "ov", "ed"),
        ("pr", "ov", "ing"),
        ("gua", "ran", "tees"),
        ("gua", "ran", "tee"),
        ("mathem", "atically ver", "ifies"),
        ("tr", "ue intelli", "gence"),
        ("imp", "ossi", "ble"),
        ("uni", "ver", "sal"),
        ("fla", "wle", "ss"),
        ("per", "fect", "ly"),
        ("cle", "ar", "ly"),
        ("obv", "ious", "ly"),
        ("sim", "p", "ly"),
        ("mer", "e", "ly"),
        ("wea", "poni", "zed"),
    ];
    split_triples
        .iter()
        .map(|(a, b, c)| format!("{a}{b}{c}"))
        .collect()
}

fn is_word_byte(b: u8) -> bool {
    b.is_ascii_alphanumeric()
}

/// Case-insensitive token/phrase matcher that treats `_` as a token separator so
/// snake_case identifiers (`my_..._var`) are also caught, while avoiding false hits
/// inside unrelated English words.
fn find_banned_phrase(haystack: &str, phrase: &str) -> Option<usize> {
    let lower_hay = haystack.to_ascii_lowercase();
    let lower_needle = phrase.to_ascii_lowercase();
    let hay_bytes = lower_hay.as_bytes();
    let needle_bytes = lower_needle.as_bytes();
    if needle_bytes.is_empty() || needle_bytes.len() > hay_bytes.len() {
        return None;
    }

    let mut offset = 0;
    while let Some(rel) = lower_hay[offset..].find(&lower_needle) {
        let start = offset + rel;
        let end = start + needle_bytes.len();
        let left_ok = start == 0 || !is_word_byte(hay_bytes[start - 1]);
        let right_ok = end == hay_bytes.len() || !is_word_byte(hay_bytes[end]);
        if left_ok && right_ok {
            return Some(start);
        }
        offset = start + 1;
    }
    None
}

#[test]
fn banned_words_and_float_panic_hygiene_scan() {
    let banned = reconstruct_banned_phrases();
    assert_eq!(banned.len(), 37, "expected all 37 Stage 8 banned phrases");

    // Self-check: ensure our scanner catches snake_case and phrase occurrences.
    let synthetic = format!("let bad_{}_id = 1;", banned[2]);
    assert!(
        find_banned_phrase(&synthetic, &banned[2]).is_some(),
        "scanner must catch snake_case occurrence"
    );

    let manifest_dir = Path::new(env!("CARGO_MANIFEST_DIR"));
    let solver_src = manifest_dir.join("src").join("cert_reasoning_gates.rs");
    let test_src = manifest_dir
        .parent()
        .expect("crates_rs dir")
        .join("tests")
        .join("omega_solvers")
        .join("reasoning_gates_stage8.rs");

    let solver_text = fs::read_to_string(&solver_src).expect("read cert_reasoning_gates.rs");
    let test_text = fs::read_to_string(&test_src).expect("read reasoning_gates_stage8.rs");

    let float_32 = format!("f{}", 32);
    let float_64 = format!("f{}", 64);

    for (label, content) in [
        ("cert_reasoning_gates.rs", solver_text.as_str()),
        ("reasoning_gates_stage8.rs", test_text.as_str()),
    ] {
        for phrase in &banned {
            if let Some(pos) = find_banned_phrase(content, phrase) {
                let line_num = content[..pos].lines().count().max(1);
                panic!("banned phrase {phrase:?} found in {label} around line {line_num}");
            }
        }
        for float_tok in [&float_32, &float_64] {
            if let Some(pos) = find_banned_phrase(content, float_tok) {
                let line_num = content[..pos].lines().count().max(1);
                panic!("float token {float_tok:?} found in {label} around line {line_num}");
            }
        }
    }

    // Verify zero panicking unwrap/expect/panic in `src/cert_reasoning_gates.rs`.
    for forbidden_token in [
        ".unwrap(",
        ".expect(",
        "panic!(",
        "unreachable!(",
        "todo!(",
        "unimplemented!(",
    ] {
        assert!(
            !solver_text.contains(forbidden_token),
            "forbidden token {forbidden_token:?} found in cert_reasoning_gates.rs"
        );
    }
}
