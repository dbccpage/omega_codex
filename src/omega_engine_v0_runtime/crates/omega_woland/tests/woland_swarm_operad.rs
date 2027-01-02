//! Bounded verification for the ported Woland swarm composition
//! (`omega_woland::woland_swarm_operad`), OE composition-recovery pass,
//! 2027-01-02. Adapted from the historical evidence suite at
//! `atlas/ANA-005-OPERADS/code/tests/woland_swarm_operad.rs`, rebound to the
//! canonical estate crates. AuthorityEffect: None.
//!
//! Covers: (i) one admissible five-seat handoff sequence through the full
//! 7-stage perimeter producing a verified `WolandOperadReceipt`;
//! (ii) negative controls — a blind-handoff violation (Discriminate saw the
//! Construct output) and a premature Integrate are refused.

use omega_operad_canon::OperadColour;
use omega_symbol_game_runtime::operand::{OperandStatus, SkillOperandV1};
use omega_woland::woland_swarm_operad::{
    BudgetLedgerState, ImmuneScreenAdapterVerdict, SeatId, SeatOutcome, SwarmSpecialization,
    SwarmStage, SwarmWing, WolandSwarmOperad, AUTHORITY_EFFECT_NONE, SWARM_SEATS, SWARM_STAGES,
};
use pfp_operads::families::immune_port::{ImmuneScreenRequestV1, LocalImmuneScreenPort};
use sha2::{Digest, Sha256};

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
        replay_evidence_hash: "0".repeat(64),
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
    BudgetLedgerState::DispatchedInFlight {
        reserved_micro_usd: 1_000,
    }
    .settle(750)
    .unwrap()
}

#[test]
fn admissible_five_seat_handoff_issues_verified_receipt() {
    assert_eq!(SWARM_SEATS.len(), 5);
    assert_eq!(SWARM_STAGES.len(), 7);
    let (operad, child_spec) = operad();
    let seats = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
        SeatOutcome::new(SeatId::Check, "sha256:ccc", true).unwrap(),
        SeatOutcome::new(SeatId::Critique, "sha256:ddd", true).unwrap(),
        SeatOutcome::new(SeatId::Integrate, "sha256:eee", true).unwrap(),
    ];
    let operands = [sample_operand()];
    let (receipt, picked, verdict) = operad
        .validate_and_issue_receipt(
            "rcpt-woland-composition-recovery-001",
            &child_spec,
            &seats,
            &SWARM_STAGES,
            &["C", "R", "E", "I", "Λ", "D", "M", "T"],
            &operands,
            Some("Audit"),
            &LocalImmuneScreenPort,
            &immune_request(b"{\"clean\":1}"),
            settled_budget(),
            vec!["closed_c10".to_owned(), "blind_discriminate".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap();

    assert_eq!(picked.len(), 1);
    assert_eq!(verdict, ImmuneScreenAdapterVerdict::AllowDiagnostic);
    assert_eq!(receipt.seat, SeatId::Integrate);
    assert_eq!(receipt.stage, SwarmStage::Close);
    assert_eq!(receipt.authority_effect, AUTHORITY_EFFECT_NONE);
    assert_eq!(receipt.authorized_by, None);
    receipt.verify().unwrap();
}

#[test]
fn inadmissible_handoffs_are_refused() {
    let (operad, child_spec) = operad();
    let operands = [sample_operand()];

    // Blind-handoff violation: Discriminate saw the Construct output.
    let leaked = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", true).unwrap(),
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
            &immune_request(b"{\"clean\":1}"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "BLIND_HANDOFF_VIOLATION");

    // Premature Integrate: Check and Critique have not recorded outcomes.
    let premature = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
        SeatOutcome::new(SeatId::Integrate, "sha256:eee", true).unwrap(),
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
            &immune_request(b"{\"clean\":1}"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "BLIND_HANDOFF_VIOLATION");

    // Stage-order violation: Close before Intake.
    let ok_seats = [
        SeatOutcome::new(SeatId::Construct, "sha256:aaa", false).unwrap(),
        SeatOutcome::new(SeatId::Discriminate, "sha256:bbb", false).unwrap(),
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
            &immune_request(b"{\"clean\":1}"),
            settled_budget(),
            vec!["closed_c10".to_owned()],
            vec!["verified_woland_step".to_owned()],
        )
        .unwrap_err();
    assert_eq!(err.code, "STAGE_ORDER_VIOLATION");
}
