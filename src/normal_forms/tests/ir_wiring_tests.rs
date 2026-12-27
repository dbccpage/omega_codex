//! Falsifying tests for NF-IR operadic wiring, 7-level terminal severity
//! semilattice laws, Merkle loss-chain verification, and independent verifier
//! authorization guards (`NF-34`).

use normal_forms::contracts::CanonicalTerminal;
use normal_forms::ir::{
    evaluate_wiring_dag, guard_pass, is_admitted_terminal_name, join_canonical_terminal_names,
    join_canonical_terminals, leaf_pass, lower_coda_mur_to_kernel_spec, par_passes, seq_passes,
    terminal_severity_rank_name, verify_merkle_loss_chain, NFKernelSpec, Row,
    DEFAULT_PRODUCER_IDENTITY, TERMINAL_SEVERITY_NAMES, TERMINAL_SEVERITY_ORDER,
};
use serde_json::{json, Value};

fn row(pairs: &[(&str, Value)]) -> Row {
    let mut m = Row::new();
    for (k, v) in pairs {
        m.insert((*k).to_string(), v.clone());
    }
    m
}

#[test]
fn seven_level_semilattice_laws_and_unknown_fail_closed() {
    assert_eq!(TERMINAL_SEVERITY_ORDER.len(), 7);
    assert_eq!(TERMINAL_SEVERITY_NAMES.len(), 7);
    assert_eq!(terminal_severity_rank_name("UnknownTerminal"), 6);
    assert!(is_admitted_terminal_name("Preserve"));
    assert!(is_admitted_terminal_name("Repair"));
    assert!(is_admitted_terminal_name("Quarantine"));
    assert!(!is_admitted_terminal_name("Recompute"));
    assert!(!is_admitted_terminal_name("Invalidate"));
    assert!(!is_admitted_terminal_name("Reject"));
    assert!(!is_admitted_terminal_name("Refuse"));

    for &a in &TERMINAL_SEVERITY_ORDER {
        assert_eq!(join_canonical_terminals(&[a, a]), a);
        assert_eq!(join_canonical_terminals(&[CanonicalTerminal::Preserve, a]), a);
        for &b in &TERMINAL_SEVERITY_ORDER {
            assert_eq!(join_canonical_terminals(&[a, b]), join_canonical_terminals(&[b, a]));
            for &c in &TERMINAL_SEVERITY_ORDER {
                assert_eq!(
                    join_canonical_terminals(&[join_canonical_terminals(&[a, b]), c]),
                    join_canonical_terminals(&[a, join_canonical_terminals(&[b, c])])
                );
            }
        }
    }

    assert_eq!(
        join_canonical_terminal_names(&["Repair", "Quarantine"]),
        "Quarantine"
    );
    assert_eq!(join_canonical_terminal_names::<&str>(&[]), "Preserve");
}

#[test]
fn seq_par_merkle_loss_chain_and_tamper_detection() {
    let lossy_a = lower_coda_mur_to_kernel_spec(
        &["id", "k", "drop_a"],
        &["id", "k"],
        "id",
        &["k"],
        "nf.coda.mur_transport",
        true,
    );
    let fd_b = NFKernelSpec::new("nf.classical.bcnf", "id", &["id", "k", "drop_a"], &["id"], &["k"]);
    let rows = vec![
        row(&[("id", json!("r0")), ("k", json!("k0")), ("drop_a", json!("d0"))]),
        row(&[("id", json!("r1")), ("k", json!("k1")), ("drop_a", json!("d1"))]),
    ];

    let seq_node = seq_passes(vec![leaf_pass(lossy_a.clone()), leaf_pass(fd_b.clone())], true);
    let seq_rec = evaluate_wiring_dag(&seq_node, &rows);
    assert!(seq_rec.admitted);
    assert_eq!(seq_rec.canonical_terminal, "Quarantine");
    assert_eq!(seq_rec.loss_chain.len(), 1);
    assert!(verify_merkle_loss_chain(
        &seq_rec.loss_chain,
        seq_rec.loss_chain_head_digest.as_deref()
    ));

    // Tampered chain entry or missing head digest must fail verification.
    let mut tampered = seq_rec.loss_chain.clone();
    tampered[0].ledger_digest = "f".repeat(64);
    assert!(!verify_merkle_loss_chain(
        &tampered,
        seq_rec.loss_chain_head_digest.as_deref()
    ));
    assert!(!verify_merkle_loss_chain(&seq_rec.loss_chain, None));

    // Parallel fan-out/fan-in is order-independent on loss chain head digest.
    let par_ab = par_passes(vec![leaf_pass(lossy_a.clone()), leaf_pass(fd_b.clone())]);
    let par_ba = par_passes(vec![leaf_pass(fd_b), leaf_pass(lossy_a)]);
    let rec_ab = evaluate_wiring_dag(&par_ab, &rows);
    let rec_ba = evaluate_wiring_dag(&par_ba, &rows);
    assert_eq!(rec_ab.canonical_terminal, "Quarantine");
    assert_eq!(rec_ab.loss_chain_head_digest, rec_ba.loss_chain_head_digest);
}

#[test]
fn guard_pass_separates_certification_from_authorization() {
    let spec = NFKernelSpec::new("nf.classical.bcnf", "id", &["a", "b"], &["a"], &["b"]);
    let rows = vec![
        row(&[("id", json!("r0")), ("a", json!("x")), ("b", json!("1"))]),
        row(&[("id", json!("r1")), ("a", json!("y")), ("b", json!("2"))]),
    ];

    // Absent verifier refuses authorization while keeping certified = true.
    let no_ver = guard_pass(leaf_pass(spec.clone()), None, DEFAULT_PRODUCER_IDENTITY);
    let r_no = evaluate_wiring_dag(&no_ver, &rows);
    assert!(r_no.certified);
    assert!(!r_no.authorized);
    assert_eq!(r_no.canonical_terminal, "Refuse");
    assert_eq!(r_no.authorization_status, "certified_not_authorized");

    // Bare string verifier refused.
    let bare = guard_pass(
        leaf_pass(spec.clone()),
        Some(json!("verifier_str")),
        DEFAULT_PRODUCER_IDENTITY,
    );
    let r_bare = evaluate_wiring_dag(&bare, &rows);
    assert!(!r_bare.authorized);
    assert_eq!(r_bare.authorization_status, "unauthenticated_verifier_string");
    assert_eq!(r_bare.canonical_terminal, "Refuse");

    // Self-authorization refused.
    let self_ver = guard_pass(
        leaf_pass(spec.clone()),
        Some(json!({"verifier_identity": DEFAULT_PRODUCER_IDENTITY, "outcome": "authorized"})),
        DEFAULT_PRODUCER_IDENTITY,
    );
    let r_self = evaluate_wiring_dag(&self_ver, &rows);
    assert!(!r_self.authorized);
    assert_eq!(r_self.authorization_status, "self_authorized_violation");

    // Independent verifier authorizes cleanly.
    let ok_ver = guard_pass(
        leaf_pass(spec),
        Some(json!({"verifier_identity": "independent_auditor", "outcome": "authorized"})),
        DEFAULT_PRODUCER_IDENTITY,
    );
    let r_ok = evaluate_wiring_dag(&ok_ver, &rows);
    assert!(r_ok.admitted);
    assert!(r_ok.certified);
    assert!(r_ok.authorized);
    assert_eq!(r_ok.authorization_status, "authorized");
    assert_eq!(r_ok.canonical_terminal, "Preserve");
    assert!(!r_ok.certified_implies_authorized);
}
