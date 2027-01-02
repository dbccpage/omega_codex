//! Bounded verification for the ported Woland swarm composition
//! (`omega_woland::woland_swarm_operad`), OE composition-recovery pass,
//! 2027-01-02; updated by the L4 corrective pass the same day (real
//! SHA-256 outcome digests generated from the synthetic outcome bytes,
//! immune screen bound to the admitted artifact, validated budget
//! constructors, receipt getters). Adapted from the historical evidence
//! suite at `atlas/ANA-005-OPERADS/code/tests/woland_swarm_operad.rs`,
//! rebound to the canonical estate crates. AuthorityEffect: None.
//!
//! Covers: (i) one admissible five-seat handoff sequence through the full
//! 7-stage perimeter producing a verified composition-certified
//! `WolandOperadReceipt`; (ii) the PR #2043 corrective-pass targeted
//! negative controls (budget overrun on every admission path, empty
//! outcome digests on every admission path, receipt digest sensitivity
//! to every bound evidence component, issuer/verifier agreement,
//! effective specialization narrowing incl. CE-2043-001, DDC refusals,
//! immune-port refusals, prefix-vs-terminal separation, the AMBER
//! conservative-accounting controls, and the CE-2043-003 projection-
//! collision control). Execution status is recorded in
//! `oe-woland-composition-scoring.md`; this file asserts nothing about
//! runs that have not happened.

use omega_operad_canon::OperadColour;
use omega_symbol_game_runtime::operand::{OperandStatus, SkillOperandV1};
use omega_woland::woland_swarm_operad::{
    BudgetLedgerState, ImmuneScreenAdapterVerdict, SeatId, SeatOutcome, SwarmSpecialization,
    SwarmStage, SwarmWing, WolandSwarmOperad, AUTHORITY_EFFECT_NONE, SWARM_SEATS, SWARM_STAGES,
};
use pfp_operads::families::immune_port::{ImmuneScreenRequestV1, LocalImmuneScreenPort};
use sha2::{Digest, Sha256};

fn digest_of(bytes: &[u8]) -> String {
    hex::encode(Sha256::digest(bytes))
}

fn outcome(seat: SeatId, seed: &str, declared_saw_construct_output: bool) -> SeatOutcome {
    SeatOutcome::new(
        seat,
        digest_of(seed.as_bytes()),
        declared_saw_construct_output,
    )
    .unwrap()
}

fn sample_operand() -> SkillOperandV1 {
    let text = "check";
    SkillOperandV1 {
        operand_id: "op1".to_owned(),
        title: "op1".to_owned(),
        description: "sample".to_owned(),
        source_colour: "Code".to_owned(),
        target_colour: "Audit".to_owned(),
        ddc_motif: "CM".to_owned(),
        content_bytes_len: text.len() as u64,
        token_estimate: 100,
        status: OperandStatus::Promoted,
        prompt_injection_text: text.to_owned(),
        replay_evidence_hash: digest_of(b"op1 replay evidence"),
        authority_effect: AUTHORITY_EFFECT_NONE.to_owned(),
    }
}

fn immune_request(bytes: &[u8]) -> ImmuneScreenRequestV1 {
    ImmuneScreenRequestV1 {
        candidate_sha256: Sha256::digest(bytes).into(),
        canonical_bytes: bytes.to_vec(),
        lineage_depth: 1,
        terms_id: "terms.woland_swarm.v1".to_owned(),
        signal1_matches: vec![],
        danger: None,
    }
}

fn operad() -> (WolandSwarmOperad, SwarmSpecialization) {
    let root_spec = SwarmSpecialization::new(
        [SwarmWing::Techne, SwarmWing::Thanatos],
        ["SeatTransport".to_owned()],
        [
            OperadColour::Code,
            OperadColour::Audit,
            OperadColour::Receipt,
        ],
    );
    let child_spec = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    (WolandSwarmOperad::new(root_spec), child_spec)
}

fn settled_budget() -> BudgetLedgerState {
    BudgetLedgerState::dispatched_in_flight(1_000)
        .settle(750)
        .unwrap()
}

fn full_seats() -> [SeatOutcome; 5] {
    [
        outcome(SeatId::Construct, "construct outcome", false),
        outcome(SeatId::Discriminate, "discriminate outcome", false),
        outcome(SeatId::Check, "check outcome", true),
        outcome(SeatId::Critique, "critique outcome", true),
        outcome(SeatId::Integrate, "integrate outcome", true),
    ]
}

#[test]
fn admissible_five_seat_handoff_issues_verified_receipt() {
    assert_eq!(SWARM_SEATS.len(), 5);
    assert_eq!(SWARM_STAGES.len(), 7);
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let (receipt, picked, verdict) = operad
        .validate_and_issue_receipt(
            "rcpt-woland-composition-recovery-001",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &["C", "R", "E", "I", "Λ", "D", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            // The screened artifact is the admitted artifact: the selected
            // operand's injection text.
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap();

    assert_eq!(picked.len(), 1);
    assert_eq!(verdict, ImmuneScreenAdapterVerdict::AllowDiagnostic);
    assert_eq!(receipt.seat(), SeatId::Integrate);
    assert_eq!(receipt.stage(), SwarmStage::Close);
    assert_eq!(receipt.authority_effect(), AUTHORITY_EFFECT_NONE);
    assert_eq!(receipt.authorized_by(), None);
    assert!(receipt.composition_certified());
    receipt.verify().unwrap();
}

#[test]
fn inadmissible_handoffs_are_refused() {
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];

    // Declared-blindness violation: Discriminate declared exposure.
    let leaked = [
        outcome(SeatId::Construct, "construct outcome", false),
        outcome(SeatId::Discriminate, "discriminate outcome", true),
    ];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-leaked",
            &child_spec,
            &leaked,
            &SWARM_STAGES,
            &["C", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "BLIND_HANDOFF_VIOLATION");

    // Premature Integrate: Check and Critique have not recorded outcomes.
    let premature = [
        outcome(SeatId::Construct, "construct outcome", false),
        outcome(SeatId::Discriminate, "discriminate outcome", false),
        outcome(SeatId::Integrate, "integrate outcome", true),
    ];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-premature",
            &child_spec,
            &premature,
            &SWARM_STAGES,
            &["C", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "BLIND_HANDOFF_VIOLATION");

    // Stage-order violation: Close before Intake.
    let ok_seats = [
        outcome(SeatId::Construct, "construct outcome", false),
        outcome(SeatId::Discriminate, "discriminate outcome", false),
    ];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-stage-order",
            &child_spec,
            &ok_seats,
            &[SwarmStage::Close, SwarmStage::Intake],
            &["C", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "STAGE_ORDER_VIOLATION");
}

// =====================================================================
// PR #2043 corrective-pass targeted controls (L4 RED review + AMBER §5,
// as re-scoped by the REVIEWING.md v0.1.0 refined corrective prompt).
// =====================================================================

use omega_woland::woland_swarm_operad::{
    classify_trajectory, screen_with_immune_port, validate_complete_trajectory, validate_ddc_motif,
    validate_ddc_trace, validate_declared_blind_handoff, validate_stage_sequence,
    BudgetLedgerStateKind, IntegrityOnlyReceipt, TrajectoryCompletion, WolandOperadReceipt,
};
use pfp_operads::families::immune_port::{Danger, Match};

const TRACE: [&str; 8] = ["C", "R", "E", "I", "Λ", "D", "M", "T"];

fn issue_default() -> WolandOperadReceipt {
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    operad
        .validate_and_issue_receipt(
            "rcpt-targeted-controls",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap()
        .0
}

// ---------- BudgetLedgerState: overrun refused on every admission path ----------

#[test]
fn budget_settled_overrun_refused_by_construction_and_deserialization() {
    // Direct construction (CE-2043-002: reserved 1, spent 1,000,000).
    let err = BudgetLedgerState::settled(1, 1_000_000).unwrap_err();
    assert_eq!(err.code, "BUDGET_OVERRUN");
    let err = BudgetLedgerState::from_parts(BudgetLedgerStateKind::Settled, 1, Some(1_000_000))
        .unwrap_err();
    assert_eq!(err.code, "BUDGET_OVERRUN");
    // Deserialization runs the same validation.
    assert!(serde_json::from_str::<BudgetLedgerState>(
        r#"{"state":"Settled","reserved_micro_usd":1,"spent_micro_usd":1000000}"#
    )
    .is_err());
    // Settled without a spent value is not a settlement.
    assert!(serde_json::from_str::<BudgetLedgerState>(
        r#"{"state":"Settled","reserved_micro_usd":1,"spent_micro_usd":null}"#
    )
    .is_err());
    // Exact-budget settlement (spent == reserved) is admissible.
    assert!(BudgetLedgerState::settled(1_000_000, 1_000_000).is_ok());
}

// ---------- AMBER conservative accounting ----------

#[test]
fn amber_unsettled_states_never_claim_completion() {
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let attempt = |budget: BudgetLedgerState| {
        operad.validate_and_issue_receipt(
            "rcpt-amber",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            budget,
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
    };
    // Unknown outcome: refused — never accounted as settled.
    let err = attempt(BudgetLedgerState::outcome_unknown(1_000)).unwrap_err();
    assert_eq!(err.code, "BUDGET_NOT_SETTLED");
    // Still in flight: refused.
    let err = attempt(BudgetLedgerState::dispatched_in_flight(1_000)).unwrap_err();
    assert_eq!(err.code, "BUDGET_NOT_SETTLED");
    // Preflight-refused: refused with its own code.
    let err = attempt(BudgetLedgerState::preflight_refused(1_000)).unwrap_err();
    assert_eq!(err.code, "BUDGET_PREFLIGHT_REFUSED");
    // Conservative exposure accounting: in-flight and unknown observations
    // expose the full reserved amount, never a settled spend.
    assert_eq!(
        BudgetLedgerState::dispatched_in_flight(700).spend_micro_usd(),
        700
    );
    assert_eq!(
        BudgetLedgerState::outcome_unknown(700).spend_micro_usd(),
        700
    );
    assert_eq!(
        BudgetLedgerState::preflight_refused(700).spend_micro_usd(),
        0
    );
}

#[test]
fn amber_unsettled_observation_cannot_be_relabelled_settled_on_the_wire() {
    // An in-flight observation flipped to "Settled" on the wire is refused:
    // with no spent value it is not a settlement, and with an overrun spent
    // value it violates the settled invariant. An unsettled reservation is
    // therefore never representable as a completed settlement.
    let in_flight = BudgetLedgerState::dispatched_in_flight(1);
    let mut wire = serde_json::to_value(&in_flight).unwrap();
    wire["state"] = serde_json::json!("Settled");
    assert!(serde_json::from_value::<BudgetLedgerState>(wire.clone()).is_err());
    wire["spent_micro_usd"] = serde_json::json!(1_000_000);
    assert!(serde_json::from_value::<BudgetLedgerState>(wire).is_err());
}

// ---------- SeatOutcome: empty evidence refused on every admission path ----------

#[test]
fn seat_outcome_empty_digest_refused_by_construction_and_deserialization() {
    for bad in ["", "   ", "sha256:aaa", "not-a-digest"] {
        let err = SeatOutcome::new(SeatId::Construct, bad, false).unwrap_err();
        assert!(
            err.code == "EMPTY_EVIDENCE_DIGEST" || err.code == "INVALID_EVIDENCE_DIGEST",
            "digest '{bad}' refused with {}, expected an evidence-digest refusal",
            err.code
        );
    }
    for bad in ["", "   ", "sha256:aaa"] {
        let wire = format!(
            r#"{{"seat":"Construct","outcome_digest":"{bad}","declared_saw_construct_output":false}}"#
        );
        assert!(
            serde_json::from_str::<SeatOutcome>(&wire).is_err(),
            "wire digest '{bad}' must refuse deserialization"
        );
    }
    // A real digest round-trips.
    let good = outcome(SeatId::Construct, "roundtrip outcome", false);
    let wire = serde_json::to_string(&good).unwrap();
    assert_eq!(serde_json::from_str::<SeatOutcome>(&wire).unwrap(), good);
}

// ---------- Receipt digest sensitivity to every bound component ----------

#[test]
fn receipt_digest_changes_with_each_bound_component() {
    let base = issue_default();
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let issue = |seats: &[SeatOutcome],
                 stages: &[SwarmStage],
                 child: &SwarmSpecialization,
                 operands: &[SkillOperandV1],
                 request: &ImmuneScreenRequestV1,
                 budget: BudgetLedgerState|
     -> WolandOperadReceipt {
        operad
            .validate_and_issue_receipt(
                "rcpt-targeted-controls",
                child,
                seats,
                stages,
                &TRACE,
                operands,
                Some("Audit"),
                &LocalImmuneScreenPort,
                request,
                budget,
                vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
                vec!["verified_woland_step".to_owned()],
            )
            .unwrap()
            .0
    };

    // (a) A seat outcome digest changes.
    let mut seats = full_seats();
    seats[4] = outcome(SeatId::Integrate, "integrate outcome v2", true);
    let variant = issue(
        &seats,
        &SWARM_STAGES,
        &child_spec,
        &operands,
        &immune_request(b"check"),
        settled_budget(),
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());
    variant.verify().unwrap();

    // (b) An earlier stage changes (intermediate stages skipped).
    let variant = issue(
        &full_seats(),
        &[SwarmStage::Intake, SwarmStage::Close],
        &child_spec,
        &operands,
        &immune_request(b"check"),
        settled_budget(),
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());

    // (c) The child specialization changes (a different valid narrowing).
    let wider_child = SwarmSpecialization::new(
        [SwarmWing::Techne, SwarmWing::Thanatos],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    let variant = issue(
        &full_seats(),
        &SWARM_STAGES,
        &wider_child,
        &operands,
        &immune_request(b"check"),
        settled_budget(),
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());

    // (d) The operand selection changes.
    let mut operand2 = sample_operand();
    operand2.operand_id = "op2".to_owned();
    operand2.title = "op2".to_owned();
    operand2.prompt_injection_text = "verify".to_owned();
    operand2.content_bytes_len = 6;
    operand2.replay_evidence_hash = digest_of(b"op2 replay evidence");
    let operands2 = [operand2];
    let variant = issue(
        &full_seats(),
        &SWARM_STAGES,
        &child_spec,
        &operands2,
        &immune_request(b"verify"),
        settled_budget(),
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());

    // (e) The immune-screen evidence changes (the screen's terms id is part
    // of the bound evidence; a different *verdict* cannot occur in an
    // admissible composition — Quarantine is refused outright, see
    // immune_port_refusals).
    let mut request2 = immune_request(b"check");
    request2.terms_id = "terms.woland_swarm.v2".to_owned();
    let variant = issue(
        &full_seats(),
        &SWARM_STAGES,
        &child_spec,
        &operands,
        &request2,
        settled_budget(),
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());

    // (f) The budget observation changes.
    let budget2 = BudgetLedgerState::dispatched_in_flight(2_000)
        .settle(750)
        .unwrap();
    let variant = issue(
        &full_seats(),
        &SWARM_STAGES,
        &child_spec,
        &operands,
        &immune_request(b"check"),
        budget2,
    );
    assert_ne!(variant.digest_sha256(), base.digest_sha256());
}

// ---------- Issuer/verifier agreement ----------

#[test]
fn verify_rejects_empty_receipt_id_even_with_recomputed_digest() {
    let receipt = issue_default();
    let mut wire = serde_json::to_value(&receipt).unwrap();
    let payload = wire["canonical_payload"].as_str().unwrap().to_owned();
    let tampered_payload = payload.replace(
        &format!("\"receipt_id\":\"{}\"", receipt.receipt_id()),
        "\"receipt_id\":\"\"",
    );
    assert_ne!(tampered_payload, payload);
    wire["receipt_id"] = serde_json::json!("");
    wire["canonical_payload"] = serde_json::json!(tampered_payload);
    wire["digest_sha256"] = serde_json::json!(digest_of(tampered_payload.as_bytes()));
    assert!(serde_json::from_value::<WolandOperadReceipt>(wire).is_err());
}

#[test]
fn verify_rejects_tampered_authority_fields() {
    let receipt = issue_default();
    let mut wire = serde_json::to_value(&receipt).unwrap();
    wire["authority_effect"] = serde_json::json!("Full");
    assert!(serde_json::from_value::<WolandOperadReceipt>(wire).is_err());
    let mut wire = serde_json::to_value(&receipt).unwrap();
    wire["authorized_by"] = serde_json::json!("someone");
    assert!(serde_json::from_value::<WolandOperadReceipt>(wire).is_err());
    // A blank holds_on entry is refused at issuance (verify() runs the same
    // admission invariants inside the issuance path).
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-blank-terms",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec![" ".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "MISSING_TERMS");
}

// ---------- CE-2043-003 projection collision, pinned ----------

#[test]
fn projection_collision_control() {
    // Two materially different evidence sets (different seat-outcome
    // digests, different budget) sharing trace + terms produce the
    // IDENTICAL legacy receipt projection — the pre-repair receipt bound
    // only the trace and terms (CE-2043-003, demonstrated concretely).
    let legacy_projection = |receipt: &WolandOperadReceipt| {
        let payload = serde_json::json!({
            "ddc_trace": receipt.ddc_trace(),
            "holds_on": receipt.holds_on(),
            "supplies_terms": receipt.supplies_terms(),
            "seat": receipt.seat().as_str(),
            "stage": receipt.stage().as_str(),
        });
        digest_of(serde_json::to_string(&payload).unwrap().as_bytes())
    };
    let a = issue_default();
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let mut seats = full_seats();
    seats[0] = outcome(SeatId::Construct, "B construct outcome", false);
    seats[4] = outcome(SeatId::Integrate, "B integrate outcome", true);
    let b = operad
        .validate_and_issue_receipt(
            "rcpt-targeted-controls",
            &child_spec,
            &seats,
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            BudgetLedgerState::dispatched_in_flight(9_999)
                .settle(9_999)
                .unwrap(),
            vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap()
        .0;
    assert_eq!(legacy_projection(&a), legacy_projection(&b));
    // Under the composition-certified receipt the collision is impossible:
    // the full evidence is bound and the digests differ.
    assert_ne!(a.digest_sha256(), b.digest_sha256());
    assert!(a.composition_certified() && b.composition_certified());
    // The legacy projection's honest modern form is integrity-only.
    let ops = validate_ddc_trace(&TRACE).unwrap();
    let legacy = IntegrityOnlyReceipt::issue_integrity_only(
        "legacy-projection",
        SeatId::Integrate,
        SwarmStage::Close,
        &ops,
        vec!["closed_c10".to_owned()],
        vec!["verified_woland_step".to_owned()],
    )
    .unwrap();
    assert!(!legacy.composition_certified());
    assert_eq!(legacy.attestation(), "integrity_only");
    legacy.verify_integrity().unwrap();
}

// ---------- Specialization narrowing + CE-2043-001 effective constraint ----------

#[test]
fn narrow_to_refuses_widening_on_wings_ports_and_colours() {
    let (operad, child_spec) = operad();
    let root = &operad.root_specialization;
    // Widening on wings.
    let wide = SwarmSpecialization::new(
        [SwarmWing::Techne, SwarmWing::Panepistimion],
        ["SeatTransport".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    assert_eq!(
        root.narrow_to(&wide).unwrap_err().code,
        "SPECIALIZATION_WIDENING_REFUSED"
    );
    // Widening on ports.
    let wide = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned(), "OtherPort".to_owned()],
        [OperadColour::Code, OperadColour::Audit],
    );
    assert_eq!(
        root.narrow_to(&wide).unwrap_err().code,
        "SPECIALIZATION_WIDENING_REFUSED"
    );
    // Widening on colours.
    let wide = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        [
            OperadColour::Code,
            OperadColour::Audit,
            OperadColour::Receipt,
        ],
    );
    assert_eq!(
        root.narrow_to(&wide).unwrap_err().code,
        "SPECIALIZATION_WIDENING_REFUSED"
    );
    // Equal and narrower are admissible.
    assert!(root.narrow_to(&child_spec).is_ok());
    assert!(root.narrow_to(root).is_ok());
}

#[test]
fn ce_2043_001_child_colours_constrain_operand_selection() {
    let (operad, child_spec) = operad();
    // An operand whose target colour (Receipt) is inside the ROOT but
    // outside the narrowed child is refused, not admitted.
    let mut outside = sample_operand();
    outside.target_colour = "Receipt".to_owned();
    let operands = [outside];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-ce001",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Receipt"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "SPECIALIZATION_COLOUR_OUTSIDE_CHILD");
    // The review's concrete case: child colours empty + Audit operand.
    let empty_child = SwarmSpecialization::new(
        [SwarmWing::Techne],
        ["SeatTransport".to_owned()],
        Vec::<OperadColour>::new(),
    );
    let operands = [sample_operand()];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-ce001-empty",
            &empty_child,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "SPECIALIZATION_COLOUR_OUTSIDE_CHILD");
}

// ---------- DDC refusals ----------

#[test]
fn ddc_trace_and_motif_refusals() {
    assert_eq!(validate_ddc_trace(&[]).unwrap_err().code, "BAD_DDC_TRACE");
    assert_eq!(
        validate_ddc_trace(&["C", "P"]).unwrap_err().code,
        "INVALID_DDC_LETTER"
    );
    assert_eq!(
        validate_ddc_trace(&["X"]).unwrap_err().code,
        "INVALID_DDC_LETTER"
    );
    assert_eq!(
        validate_ddc_trace(&["c"]).unwrap_err().code,
        "INVALID_DDC_LETTER"
    );
    assert!(validate_ddc_trace(&TRACE).is_ok());
    assert_eq!(
        validate_ddc_motif("CP").unwrap_err().code,
        "INVALID_DDC_MOTIF"
    );
    assert_eq!(
        validate_ddc_motif("").unwrap_err().code,
        "INVALID_DDC_MOTIF"
    );
    assert_eq!(
        validate_ddc_motif("CX").unwrap_err().code,
        "INVALID_DDC_MOTIF"
    );
    assert!(validate_ddc_motif("CM").is_ok());
}

// ---------- Immune port refusals ----------

#[test]
fn immune_port_refusals() {
    // Candidate digest mismatch.
    let mut req = immune_request(b"check");
    req.candidate_sha256 = Sha256::digest(b"other").into();
    let err = screen_with_immune_port(&LocalImmuneScreenPort, &req).unwrap_err();
    assert_eq!(err.code, "CANDIDATE_DIGEST_MISMATCH");
    // Two-signal collapse: Signal 1 match without Signal 2 danger.
    let mut req = immune_request(b"check");
    req.signal1_matches = vec![Match {
        detector: "rule-1".to_owned(),
        epitope: "epitope-1".to_owned(),
        text: "check".to_owned(),
        offset: 0,
    }];
    let err = screen_with_immune_port(&LocalImmuneScreenPort, &req).unwrap_err();
    assert_eq!(err.code, "TWO_SIGNAL_COLLAPSE");
    // Quarantine: both signals, independent host observer.
    let mut req = immune_request(b"check");
    req.signal1_matches = vec![Match {
        detector: "rule-1".to_owned(),
        epitope: "epitope-1".to_owned(),
        text: "check".to_owned(),
        offset: 0,
    }];
    req.danger = Some(Danger::observed(
        "REPLAY_FAILURE",
        "host.ast_parse",
        "independent host-side evidence",
    ));
    let verdict = screen_with_immune_port(&LocalImmuneScreenPort, &req).unwrap();
    assert!(matches!(
        verdict,
        omega_woland::woland_swarm_operad::ImmuneScreenAdapterVerdict::Quarantine { .. }
    ));
    // And a quarantined candidate is refused by the composition itself.
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-quarantine",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &req,
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "IMMUNE_QUARANTINE");
    // Screened artifact != admitted artifact is refused before screening.
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-unbound-screen",
            &child_spec,
            &full_seats(),
            &SWARM_STAGES,
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"{\"clean\":1}"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "IMMUNE_ARTIFACT_BINDING_MISMATCH");
}

// ---------- Empty / duplicate seats and stages; prefix vs terminal ----------

#[test]
fn empty_and_duplicate_seat_and_stage_refusals() {
    assert_eq!(
        validate_declared_blind_handoff(&[]).unwrap_err().code,
        "EMPTY_SEAT_OUTCOMES"
    );
    let dup = [
        outcome(SeatId::Construct, "one", false),
        outcome(SeatId::Construct, "two", false),
    ];
    assert_eq!(
        validate_declared_blind_handoff(&dup).unwrap_err().code,
        "DUPLICATE_SEAT_OUTCOME"
    );
    assert_eq!(
        validate_stage_sequence(&[]).unwrap_err().code,
        "EMPTY_STAGE_SEQUENCE"
    );
    assert_eq!(
        validate_stage_sequence(&[SwarmStage::Intake, SwarmStage::Intake])
            .unwrap_err()
            .code,
        "STAGE_ORDER_VIOLATION"
    );
}

#[test]
fn prefix_is_not_terminal() {
    // Full seats, stages stop before Close: a valid prefix, not complete.
    assert_eq!(
        classify_trajectory(&full_seats(), &[SwarmStage::Intake]).unwrap(),
        TrajectoryCompletion::Incomplete
    );
    // Construct-only with stage Close: still incomplete (seat terminal
    // marker missing) — the pre-repair conflation case.
    let prefix = [outcome(SeatId::Construct, "only construct", false)];
    assert_eq!(
        classify_trajectory(&prefix, &SWARM_STAGES).unwrap(),
        TrajectoryCompletion::Incomplete
    );
    assert_eq!(
        validate_complete_trajectory(&prefix, &SWARM_STAGES)
            .unwrap_err()
            .code,
        "INCOMPLETE_TRAJECTORY"
    );
    assert_eq!(
        classify_trajectory(&full_seats(), &SWARM_STAGES).unwrap(),
        TrajectoryCompletion::Complete
    );
    // Issuance over a prefix is refused.
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];
    let err = operad
        .validate_and_issue_receipt(
            "rcpt-prefix",
            &child_spec,
            &full_seats(),
            &[SwarmStage::Intake],
            &TRACE,
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"check"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "INCOMPLETE_TRAJECTORY");
}
