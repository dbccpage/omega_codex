//! Falsifying contract tests (`NF-01`, `NF-02`, `NF-25`).
//!
//! AuthorityEffect: None.

use normal_forms::contracts::{
    audit_contracts_json_dir, validate_contract, AuthorityEffect, BoundaryError, BoundaryRecord,
    CanonicalTerminal, ContractStem, ContractViolation, NormalFormContract,
    CANONICAL_TERMINAL_NAMES, CLASSICAL_TRUE_NF_IDS,
};
use normal_forms::{AUTHORITY_EFFECT, CERTIFIED_IMPLIES_AUTHORIZED};
use std::path::Path;

#[test]
fn crate_constants_enforce_no_authority() {
    assert_eq!(AUTHORITY_EFFECT, AuthorityEffect::None);
    const { assert!(!CERTIFIED_IMPLIES_AUTHORIZED) };
}

#[test]
fn authority_effect_strict_deserialization_refuses_escalation() {
    let ok: Result<AuthorityEffect, _> = serde_json::from_str("\"None\"");
    assert_eq!(ok.expect("None must parse"), AuthorityEffect::None);

    let bad: Result<AuthorityEffect, _> = serde_json::from_str("\"Promote\"");
    assert!(bad.is_err(), "non-None authority_effect must be refused");
}

#[test]
fn all_16_canonical_terminals_roundtrip_and_unknown_refused() {
    assert_eq!(CANONICAL_TERMINAL_NAMES.len(), 16);
    for name in CANONICAL_TERMINAL_NAMES {
        assert!(
            CanonicalTerminal::parse(name).is_some(),
            "missing canonical terminal {name}"
        );
    }
    assert!(CanonicalTerminal::parse("AllowExecution").is_none());
    assert!(CanonicalTerminal::parse("Authorized").is_none());
}

#[test]
fn stem_parser_accepts_three_part_nf_and_rejects_malformed() {
    let stem = ContractStem::parse("nf.classical.bcnf").expect("valid stem");
    assert_eq!(stem.domain, "classical");
    assert_eq!(stem.form, "bcnf");

    let dash = ContractStem::parse("nf.operational.schema-totality").expect("valid dashed stem");
    assert_eq!(dash.form, "schema-totality");

    for bad in [
        "bcnf",
        "nf.classical",
        "nf.classical.bcnf.v1",
        "nf.Classical.bcnf",
        "xx.classical.bcnf",
        "nf..bcnf",
    ] {
        assert!(ContractStem::parse(bad).is_err(), "must reject {bad:?}");
    }
}

#[test]
fn wire_format_roundtrip_matches_legacy_contract_aliases() {
    let raw = r#"{
        "identity": {
            "contract_id": "nf.runtime.zfnf",
            "version": "v1.0.0",
            "authority_effect": "None"
        },
        "classification": {
            "normal_form": "ZFNF",
            "verification_profile": "executable"
        },
        "specification_hash": "a1b2c3d4e5f6"
    }"#;
    let contract: NormalFormContract = serde_json::from_str(raw).expect("parse wire format");
    assert_eq!(contract.identity.contract_id(), "nf.runtime.zfnf");
    assert_eq!(contract.classification.normal_form(), "ZFNF");
    assert_eq!(contract.classification.verification_profile(), "executable");
    assert_eq!(contract.authority_tag(), Ok(AuthorityEffect::None));
    assert_eq!(validate_contract(&contract), Ok(()));

    let serialized = serde_json::to_string(&contract).expect("serialize");
    let rt: NormalFormContract = serde_json::from_str(&serialized).expect("roundtrip");
    assert_eq!(contract, rt);
}

#[test]
fn authority_escalation_and_category_confusion_are_refused() {
    let escalated_raw = r#"{
        "schema_version": "smplx.nf.contract.v0",
        "identity": {
            "id": "nf.change.bqnf",
            "authority_effect": "Promote"
        },
        "certified_implies_authorized": true,
        "quadrilateral": {
            "qualifies_as_true_normal_form": true,
            "qualifies_as_extended_form": true
        },
        "canonical_terminal_map": {
            "ok": "ApproveProduction"
        }
    }"#;
    let contract: NormalFormContract = serde_json::from_str(escalated_raw).expect("parse");
    let violations = validate_contract(&contract).expect_err("must refuse");
    assert!(violations
        .iter()
        .any(|v| matches!(v, ContractViolation::AuthorityEscalation { .. })));
    assert!(violations
        .iter()
        .any(|v| matches!(v, ContractViolation::CategoryConfusion { .. })));
    assert!(violations
        .iter()
        .any(|v| matches!(v, ContractViolation::UnknownCanonicalTerminal { .. })));
}

#[test]
fn boundary_record_enforces_capacity_and_non_empty_invariants() {
    let admitted = BoundaryRecord::try_admit(3, 8).expect("valid admission");
    assert_eq!(admitted.admitted_items(), 3);
    assert_eq!(admitted.capacity_bound(), 8);
    assert_eq!(admitted.remaining_capacity(), 5);

    assert!(BoundaryRecord::try_admit(8, 8).is_ok());
    assert_eq!(
        BoundaryRecord::try_admit(9, 8),
        Err(BoundaryError::ExceedsCapacity {
            admitted_items: 9,
            capacity_bound: 8
        })
    );
    assert_eq!(
        BoundaryRecord::try_admit(0, 8),
        Err(BoundaryError::EmptyAdmission)
    );
    assert_eq!(
        BoundaryRecord::try_admit(1, 0),
        Err(BoundaryError::CapacityZero)
    );
    assert_eq!(
        BoundaryError::EmptyAdmission.violated_invariant(),
        "admitted_items >= 1"
    );
    assert_eq!(
        BoundaryError::CapacityZero.violated_invariant(),
        "capacity_bound >= 1"
    );
}

#[test]
fn live_corpus_audit_matches_112_ids_and_11_true_nfs() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../dag/derivations/10_snf_retirement/contracts_json");
    assert!(dir.is_dir(), "expected contracts_json dir at {dir:?}");

    let audit = audit_contracts_json_dir(&dir).expect("corpus audit must parse");
    assert_eq!(audit.distinct_ids.len(), 112);
    assert_eq!(audit.true_nf_ids.len(), 11);
    assert_eq!(audit.extended_ids.len(), 101);
    for id in CLASSICAL_TRUE_NF_IDS {
        assert!(audit.true_nf_ids.contains(id), "missing true NF {id}");
    }
    assert!(
        audit.duplicate_ids.contains_key("nf.physics.bqnf_fsign"),
        "expected known duplicate nf.physics.bqnf_fsign"
    );
    for v in &audit.violations {
        assert!(
            !matches!(
                v,
                ContractViolation::AuthorityEscalation { .. }
                    | ContractViolation::CategoryConfusion { .. }
            ),
            "unexpected hard violation in live corpus: {v}"
        );
    }
}

