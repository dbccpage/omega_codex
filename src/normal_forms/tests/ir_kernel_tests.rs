//! Falsifying tests for the NF-IR witness micro-kernel, FD/CODA_MUR lowering,
//! sealed `LossLedger` custody, `SeededMt19937`, and `decode_from_finite` (`NF-16`, `NF-34`).

use std::collections::BTreeMap;

use normal_forms::composition::ledger::verify_loss_ledger_integrity;
use normal_forms::ir::{
    decode_from_finite, evaluate_fds_via_kernel, evaluate_nf_kernel, evaluate_nf_kernel_with,
    lower_coda_mur_to_kernel_spec, lower_fd_to_kernel_spec, ordered_union, val_eq, val_repr,
    val_str, LawMode, NFKernelSpec, Row, SeededMt19937,
};
use normal_forms::relational::schema::{attr_set, FunctionalDependency};
use serde_json::{json, Value};

fn row(pairs: &[(&str, Value)]) -> Row {
    let mut m = Row::new();
    for (k, v) in pairs {
        m.insert((*k).to_string(), v.clone());
    }
    m
}

#[test]
fn level00_support_floor_irreflexivity_and_ghost_distinction_refusals() {
    let spec = NFKernelSpec::new("nf.wdp.wdnf", "id", &["a", "b"], &["a"], &["b"]);

    // Empty and singleton carriers refuse with SubsingletonCollapseRefusal.
    let empty_rec = evaluate_nf_kernel(&spec, &[]);
    assert!(!empty_rec.admitted);
    assert_eq!(empty_rec.canonical_terminal, "Refuse");
    assert_eq!(empty_rec.local_terminal, "SubsingletonCollapseRefusal");
    assert!(!empty_rec.authorized);
    assert_eq!(empty_rec.authority_effect, "None");
    assert!(!empty_rec.certified_implies_authorized);

    let single = vec![row(&[("id", json!("r0")), ("a", json!("x")), ("b", json!(1))])];
    let single_rec = evaluate_nf_kernel(&spec, &single);
    assert!(!single_rec.admitted);
    assert_eq!(single_rec.canonical_terminal, "Refuse");

    let two = vec![
        row(&[("id", json!("r0")), ("a", json!("x")), ("b", json!(1))]),
        row(&[("id", json!("r1")), ("a", json!("x")), ("b", json!(1))]),
    ];
    // Undeclared irreflexivity refuses.
    let undecl = evaluate_nf_kernel_with(&spec, &two, None, false);
    assert!(!undecl.admitted);
    assert_eq!(undecl.local_terminal, "RequireIrreflexivityDeclaration");
    assert_eq!(undecl.canonical_terminal, "Refuse");

    // Self-difference rejects.
    let self_pair = vec![("r0".to_string(), "r0".to_string())];
    let self_rec = evaluate_nf_kernel_with(&spec, &two, Some(&self_pair), true);
    assert!(!self_rec.admitted);
    assert_eq!(self_rec.local_terminal, "IrreflexivityViolation");
    assert_eq!(self_rec.canonical_terminal, "Reject");

    // Ghost distinction rejects when asserted pair matches across all distinction fields.
    let ghost_pair = vec![("r0".to_string(), "r1".to_string())];
    let ghost_rec = evaluate_nf_kernel_with(&spec, &two, Some(&ghost_pair), true);
    assert!(!ghost_rec.admitted);
    assert_eq!(ghost_rec.local_terminal, "GhostDistinctionViolation");
    assert_eq!(ghost_rec.canonical_terminal, "Reject");

    // Missing protected law declaration refuses.
    let no_prot = NFKernelSpec::new("nf.derivation.obnf", "id", &["a"], &["a"], &[] as &[&str]);
    let distinct_two = vec![
        row(&[("id", json!("r0")), ("a", json!("x"))]),
        row(&[("id", json!("r1")), ("a", json!("y"))]),
    ];
    let np_rec = evaluate_nf_kernel(&no_prot, &distinct_two);
    assert!(!np_rec.admitted);
    assert_eq!(np_rec.local_terminal, "RequireProtectedLawDeclaration");
    assert_eq!(np_rec.canonical_terminal, "Refuse");
}

#[test]
fn functional_dependency_lowering_and_witness_extraction() {
    let rows = vec![
        row(&[("id", json!("r0")), ("dept", json!("eng")), ("mgr", json!("alice"))]),
        row(&[("id", json!("r1")), ("dept", json!("eng")), ("mgr", json!("bob"))]),
        row(&[("id", json!("r2")), ("dept", json!("ops")), ("mgr", json!("carol"))]),
    ];
    let fd = match FunctionalDependency::new(attr_set(["dept"]), attr_set(["mgr"])) {
        Ok(f) => f,
        Err(e) => panic!("fd build failed: {e}"),
    };
    let spec = lower_fd_to_kernel_spec(&fd, "id", &["dept", "mgr"], "nf.classical.bcnf", true);
    let rec = evaluate_nf_kernel(&spec, &rows);
    assert!(!rec.admitted);
    assert_eq!(rec.canonical_terminal, "Reject");
    assert_eq!(rec.local_terminal, "PromoteToObstruction");
    let Some(cx) = rec.minimal_counterexample else {
        panic!("expected minimal counterexample");
    };
    assert_eq!(cx.left_id, "r0");
    assert_eq!(cx.right_id, "r1");
    assert_eq!(cx.feature, "mgr");

    // Empty dependency list checks key against whole heading and passes on unique keys.
    let ok_rec = evaluate_fds_via_kernel(&rows, &[], "id", &["id", "dept", "mgr"], "nf.classical.1nf");
    assert!(ok_rec.admitted);
    assert_eq!(ok_rec.canonical_terminal, "Preserve");

    // Non-empty violating dependency list fails closed.
    let bad_fd_rec = evaluate_fds_via_kernel(&rows, &[fd], "id", &["id", "dept", "mgr"], "nf.classical.3nf");
    assert!(!bad_fd_rec.admitted);
    assert_eq!(bad_fd_rec.canonical_terminal, "Reject");

    // Missing required attribute refuses with PromoteToObstruction.
    let missing_rows = vec![
        row(&[("id", json!("r0")), ("dept", json!("eng"))]),
        row(&[("id", json!("r1")), ("dept", json!("ops")), ("mgr", json!("carol"))]),
    ];
    let miss_rec = evaluate_nf_kernel(&spec, &missing_rows);
    assert!(!miss_rec.admitted);
    assert_eq!(miss_rec.local_terminal, "PromoteToObstruction");
    assert_eq!(miss_rec.canonical_terminal, "Reject");
}

#[test]
fn coda_mur_transport_seals_loss_ledger_and_rejects_protected_drop_or_collision() {
    let lossy_spec = lower_coda_mur_to_kernel_spec(
        &["id", "secret", "extra"],
        &["id", "secret"],
        "id",
        &["secret"],
        "nf.coda.mur_transport",
        true,
    );
    assert_eq!(lossy_spec.law_mode, LawMode::RepresentationTransport);
    assert!(lossy_spec.require_loss_ledger_on_admissible_collision);

    let valid_rows = vec![
        row(&[("id", json!("r0")), ("secret", json!("s0")), ("extra", json!("e0"))]),
        row(&[("id", json!("r1")), ("secret", json!("s1")), ("extra", json!("e1"))]),
    ];
    let ok_rec = evaluate_nf_kernel(&lossy_spec, &valid_rows);
    assert!(ok_rec.admitted);
    assert_eq!(ok_rec.local_terminal, "DegradedTransportWithLoss");
    assert_eq!(ok_rec.canonical_terminal, "Quarantine");
    let Some(mut ledger) = ok_rec.loss_ledger else {
        panic!("expected sealed loss ledger on erased attribute");
    };
    assert!(verify_loss_ledger_integrity(&ledger).is_ok());
    assert_eq!(ledger.erased_attributes, vec!["extra".to_string()]);
    assert_eq!(ledger.record_count, 2);

    // Tampered digest fails verification.
    ledger.merkle_digest = "0".repeat(64);
    assert!(verify_loss_ledger_integrity(&ledger).is_err());

    // Dropping a protected field from target rejects immediately.
    let drop_spec = lower_coda_mur_to_kernel_spec(
        &["id", "secret", "extra"],
        &["id", "extra"],
        "id",
        &["secret"],
        "nf.coda.mur_transport",
        true,
    );
    let drop_rec = evaluate_nf_kernel(&drop_spec, &valid_rows);
    assert!(!drop_rec.admitted);
    assert_eq!(drop_rec.local_terminal, "TransportViolation");
    assert_eq!(drop_rec.canonical_terminal, "Reject");

    // Collision on protected determinant rejects.
    let col_rows = vec![
        row(&[("id", json!("r0")), ("secret", json!("same")), ("extra", json!("e0"))]),
        row(&[("id", json!("r1")), ("secret", json!("same")), ("extra", json!("e1"))]),
    ];
    let col_rec = evaluate_nf_kernel(&lossy_spec, &col_rows);
    assert!(!col_rec.admitted);
    assert_eq!(col_rec.local_terminal, "TransportViolation");
    assert_eq!(col_rec.canonical_terminal, "Reject");
}

#[test]
fn decode_from_finite_value_helpers_and_seeded_prng_bounds() {
    let carrier = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let mut p = BTreeMap::new();
    p.insert("x".to_string(), "c1".to_string());
    p.insert("y".to_string(), "c1".to_string());
    p.insert("z".to_string(), "c2".to_string());
    let mut q_ok = BTreeMap::new();
    q_ok.insert("x".to_string(), "f1".to_string());
    q_ok.insert("y".to_string(), "f2".to_string());
    q_ok.insert("z".to_string(), "f3".to_string());
    let dec = match decode_from_finite(&carrier, &p, &q_ok) {
        Ok(d) => d,
        Err(e) => panic!("decode failed: {e}"),
    };
    assert_eq!(dec.get("f1").map(String::as_str), Some("c1"));
    assert_eq!(dec.get("f2").map(String::as_str), Some("c1"));
    assert_eq!(dec.get("f3").map(String::as_str), Some("c2"));

    let mut q_bad = q_ok.clone();
    q_bad.insert("z".to_string(), "f2".to_string());
    let err = decode_from_finite(&carrier, &p, &q_bad);
    assert!(err.is_err());

    // Exact Python bool/int equality and zero-float value helpers.
    assert!(val_eq(&json!(true), &json!(1)));
    assert!(val_eq(&json!(false), &json!(0)));
    assert!(!val_eq(&json!(true), &json!("1")));
    assert_eq!(val_str(&json!(true)), "True");
    assert_eq!(val_repr(&json!("a'b")), "'a\\'b'");
    assert_eq!(
        ordered_union(
            &["b".to_string(), "a".to_string()],
            &["a".to_string(), "c".to_string()]
        ),
        vec!["b".to_string(), "a".to_string(), "c".to_string()]
    );

    // SeededMt19937 determinism and refusal on invalid bounds.
    let mut rng_a = SeededMt19937::new(42);
    let mut rng_b = SeededMt19937::new(42);
    assert_eq!(rng_a.randint(10, 99), rng_b.randint(10, 99));
    assert_eq!(rng_a.sample(&[1, 2, 3, 4, 5, 6], 3), rng_b.sample(&[1, 2, 3, 4, 5, 6], 3));
    assert!(rng_a.getrandbits(0).is_err());
    assert!(rng_a.getrandbits(65).is_err());
    assert!(rng_a.randbelow(0).is_err());
    assert!(rng_a.randint(5, 4).is_err());
    assert!(rng_a.choice::<i32>(&[]).is_err());
    assert!(rng_a.sample(&[1, 2], 3).is_err());
}
