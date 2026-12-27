//! Falsifying domain and composition tests (`NF-15`, `NF-17`, `NF-18`, `NF-19`, `NF-26`).
//!
//! AuthorityEffect: None.

use normal_forms::composition::ledger::{
    build_sealed_loss_ledger, verify_loss_ledger_integrity, LossLedgerError, CODA_MUR_TRIGGER_ID,
};
use normal_forms::composition::sha256::sha256_hex;
use normal_forms::domain::epistemic_quotient::{observer_projection, EpistemicError, LinearMap2x3};
use normal_forms::domain::freshness::{
    evaluate_observer_freshness, is_freshness_authorized, observer_leq, FreshnessPacket,
    FreshnessTerminalRoute, ObserverSpec,
};
use normal_forms::domain::hitting_profile::{equiv_l, profile, sat_l};
use normal_forms::domain::passage::{
    col_ok, declared_p, extension_proposals, obst_p, protected_p, replay_p, retained_p, step,
    zero_decl_p, PEvent, PState,
};
use serde_json::json;
use std::collections::BTreeSet;

fn set(items: &[usize]) -> BTreeSet<usize> {
    items.iter().copied().collect()
}

#[test]
fn freshness_scope_firewall_monotonicity_and_asymmetry() {
    let strict = ObserverSpec {
        observer_id: "strict".to_string(),
        max_lag_seconds: 10,
        authorized_scopes: vec!["finance".to_string()],
    };
    let wide = ObserverSpec {
        observer_id: "wide".to_string(),
        max_lag_seconds: 60,
        authorized_scopes: vec!["finance".to_string(), "ops".to_string()],
    };
    assert!(observer_leq(&strict, &strict));
    assert!(observer_leq(&strict, &wide));
    assert!(!observer_leq(&wide, &strict));

    // Scope firewall precedes lag check.
    let unauth = FreshnessPacket {
        replica_lag_seconds: Some(0),
        packet_scope: "secret".to_string(),
    };
    assert_eq!(
        evaluate_observer_freshness(&strict, &unauth),
        FreshnessTerminalRoute::Refuse
    );
    assert!(!is_freshness_authorized(evaluate_observer_freshness(
        &strict, &unauth
    )));

    // Missing lag yields ConservativeInvalidate even when authorized.
    let missing = FreshnessPacket {
        replica_lag_seconds: None,
        packet_scope: "finance".to_string(),
    };
    assert_eq!(
        evaluate_observer_freshness(&wide, &missing),
        FreshnessTerminalRoute::ConservativeInvalidate
    );

    // Monotonicity on lag = 5.
    let fresh = FreshnessPacket {
        replica_lag_seconds: Some(5),
        packet_scope: "finance".to_string(),
    };
    assert_eq!(
        evaluate_observer_freshness(&strict, &fresh),
        FreshnessTerminalRoute::AuthorizedFresh
    );
    assert_eq!(
        evaluate_observer_freshness(&wide, &fresh),
        FreshnessTerminalRoute::AuthorizedFresh
    );

    // Asymmetry on lag = 30 (strict stale, wide fresh).
    let mid = FreshnessPacket {
        replica_lag_seconds: Some(30),
        packet_scope: "finance".to_string(),
    };
    assert_eq!(
        evaluate_observer_freshness(&strict, &mid),
        FreshnessTerminalRoute::RefreshRequired
    );
    assert_eq!(
        evaluate_observer_freshness(&wide, &mid),
        FreshnessTerminalRoute::AuthorizedFresh
    );
}

#[test]
fn eqnf_linear_kernel_perturbation_invariance_and_overflow() {
    // Kernel of [[1, 1, 1], [2, 1, 0]] contains (1, -2, 1).
    let map = LinearMap2x3 {
        m11: 1,
        m12: 1,
        m13: 1,
        m21: 2,
        m22: 1,
        m23: 0,
    };
    let v = (5, -3, 11);
    let ker = (1, -2, 1);
    assert_eq!(map.in_kernel(ker), Ok(true));
    assert_eq!(
        map.apply((v.0 + ker.0, v.1 + ker.1, v.2 + ker.2)),
        map.apply(v)
    );

    let non_ker = (1, 0, 0);
    assert_eq!(map.in_kernel(non_ker), Ok(false));
    assert_ne!(
        map.apply((v.0 + non_ker.0, v.1 + non_ker.1, v.2 + non_ker.2)),
        map.apply(v)
    );

    assert_eq!(observer_projection((7, 9, -4)), Ok((7, 9)));
    assert_eq!(
        map.apply((i128::MAX, 1, 0)),
        Err(EpistemicError::Overflow)
    );
}

#[test]
fn aonf_passage_gates_unlicensed_proposal_and_refusal_inertness() {
    // Four independent gate-omission witnesses from PrimitivePassage.lean.
    let no_zero = PState {
        occ: vec![0, 1],
        asserted: vec![(0, 1)],
        wit: vec![(0, 1)],
        prot: vec![(0, 1)],
        obs: Some(vec![vec![0]]),
        budget: 0,
        licensed: true,
        refusals: Vec::new(),
        halted: false,
    };
    assert!(retained_p(&no_zero, 0, 1) && protected_p(&no_zero, 0, 1) && declared_p(&no_zero));
    assert!(!zero_decl_p(&no_zero, 0, 1) && !obst_p(&no_zero, 0, 1));

    let no_decl = PState {
        obs: None,
        ..no_zero.clone()
    };
    assert!(!declared_p(&no_decl) && zero_decl_p(&no_decl, 0, 1) && !obst_p(&no_decl, 0, 1));

    let no_prot = PState {
        prot: Vec::new(),
        obs: Some(Vec::new()),
        ..no_zero.clone()
    };
    assert!(!protected_p(&no_prot, 0, 1) && !obst_p(&no_prot, 0, 1));

    let no_ret = PState {
        wit: Vec::new(),
        obs: Some(Vec::new()),
        ..no_zero.clone()
    };
    assert!(!retained_p(&no_ret, 0, 1) && !obst_p(&no_ret, 0, 1));

    // Reachable obstructed state with license disabled.
    let base = replay_p(
        &[
            PEvent::AdmitOcc(0),
            PEvent::AdmitOcc(1),
            PEvent::AssertWit(0, 1),
            PEvent::AdmitWit(0, 1),
            PEvent::Protect(0, 1),
            PEvent::DeclareObs,
            PEvent::SetLicense(false),
            PEvent::SetBudget(1),
        ],
        &PState::genesis(),
    );
    assert!(obst_p(&base, 0, 1));
    assert_eq!(extension_proposals(&base, 0, 1), vec![vec![0], vec![1]]);
    assert!(col_ok(&base, &[0]));

    // Unlicensed funded AddCol is inert (proposal != execution).
    let after_unlicensed = step(&base, &PEvent::AddCol(vec![0]));
    assert_eq!(after_unlicensed, base);
    assert!(obst_p(&after_unlicensed, 0, 1));

    // Refusal records refusal without mutating object stores or halting.
    let refused = step(&base, &PEvent::Refuse(0, 1));
    assert_eq!(refused.refusals, vec![(0, 1)]);
    assert_eq!(refused.occ, base.occ);
    assert_eq!(refused.wit, base.wit);
    assert_eq!(refused.prot, base.prot);
    assert_eq!(refused.obs, base.obs);
    assert_eq!(refused.budget, base.budget);
    assert!(!refused.halted);

    // Licensed funded AddCol resolves the obstruction.
    let licensed = step(&refused, &PEvent::SetLicense(true));
    let resolved = step(&licensed, &PEvent::AddCol(vec![0]));
    assert!(!obst_p(&resolved, 0, 1));
    assert_eq!(resolved.budget, 0);

    // Halt absorbs subsequent events.
    let halted = step(&resolved, &PEvent::Halt);
    assert_eq!(step(&halted, &PEvent::AdmitOcc(99)), halted);
    assert_eq!(step(&halted, &PEvent::SetBudget(10)), halted);
}

#[test]
fn hitting_profile_saturation_idempotence_and_maximality() {
    let family = vec![set(&[0, 1]), set(&[1, 2]), set(&[2, 3])];
    let a = set(&[0]);
    let s = sat_l(4, &family, &a);
    assert!(a.is_subset(&s));
    assert_eq!(profile(&family, &s), profile(&family, &a));
    assert_eq!(sat_l(4, &family, &s), s, "saturation is idempotent");

    let b = set(&[0]);
    assert!(equiv_l(&family, &a, &b));
    assert!(b.is_subset(&s));

    let c = set(&[3]);
    assert!(!equiv_l(&family, &a, &c));
    assert!(!c.is_subset(&s));
}

#[test]
fn sha256_nist_vectors_and_loss_ledger_tamper_refusal() {
    // Official NIST FIPS 180-4 SHA-256 vectors.
    assert_eq!(
        sha256_hex(b""),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        sha256_hex(b"abc"),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        sha256_hex(b"abcdbcdecdefdefgefghfghighijhijkijkljklmklmnlmnomnopnopq"),
        "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
    );

    let r1 = json!({"id": "row-1", "keep": 10, "drop_a": "secret", "drop_b": 42})
        .as_object()
        .expect("object")
        .clone();
    let r2 = json!({"id": "row-2", "keep": 20, "drop_a": "masked"})
        .as_object()
        .expect("object")
        .clone();

    let ledger = build_sealed_loss_ledger(&["drop_b", "drop_a"], &[r1, r2], "id", CODA_MUR_TRIGGER_ID)
        .expect("build sealed ledger");
    assert_eq!(ledger.erased_attributes, vec!["drop_a", "drop_b"]);
    assert_eq!(ledger.record_count, 2);
    assert_eq!(verify_loss_ledger_integrity(&ledger), Ok(()));

    // (a) Mutating one erased field value triggers DigestTampered.
    let mut mutated_field = ledger.clone();
    mutated_field.entries[0]
        .erased_fields
        .insert("drop_a".to_string(), json!("tampered"));
    assert!(matches!(
        verify_loss_ledger_integrity(&mutated_field),
        Err(LossLedgerError::DigestTampered { .. })
    ));

    // (b) Tail truncation triggers RecordCountMismatch.
    let mut truncated = ledger.clone();
    truncated.entries.pop();
    assert_eq!(
        verify_loss_ledger_integrity(&truncated),
        Err(LossLedgerError::RecordCountMismatch {
            declared: 2,
            actual: 1
        })
    );

    // (c) Editing record_count alongside truncation still triggers DigestTampered.
    truncated.record_count = 1;
    assert!(matches!(
        verify_loss_ledger_integrity(&truncated),
        Err(LossLedgerError::DigestTampered { .. })
    ));

    // (d) Unsealed ledger refused.
    let mut unsealed = ledger.clone();
    unsealed.sealed = false;
    assert_eq!(
        verify_loss_ledger_integrity(&unsealed),
        Err(LossLedgerError::UnsealedLedger)
    );

    // (e) Authority escalation refused.
    let mut escalated = ledger;
    escalated.authority_effect = "Promote".to_string();
    assert_eq!(
        verify_loss_ledger_integrity(&escalated),
        Err(LossLedgerError::AuthorityEscalation {
            actual: "Promote".to_string()
        })
    );
}

