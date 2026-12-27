//! Slice 3 falsifying tests: domain forms (ASRF, quantum, reconciliation,
//! topology, tower forms), bounded tower parser, and bounded NF-IR slice.

use normal_forms::contracts::CanonicalTerminal;
use normal_forms::domain::forms::{
    evaluate_asrf_guard, is_finite_topology, ledgers_reconcile, quantum_weights_normalized,
    tower_levels_ok, AsrfStep,
};
use normal_forms::ir::{
    decode_from_finite, evaluate_kernel, evaluate_wiring_sequence, is_admitted_terminal,
    join_canonical_terminals, lower_scalar, parse_int_scalar, KernelSpec, ScalarTerm,
    SubsumptionLattice, WiringNode,
};
use normal_forms::tower::{golden_corpus_ok, parse_tower, render_tower};
use std::collections::{BTreeMap, BTreeSet};

fn base_asrf() -> AsrfStep {
    AsrfStep {
        producer: "p1".to_string(),
        evaluator: "e1".to_string(),
        caller_hash: "h1".to_string(),
        target_content_hash: "h2".to_string(),
        depth: 1,
        max_depth: 3,
        edges: vec![("a".to_string(), "b".to_string())],
    }
}

#[test]
fn asrf_guard_refuses_self_evaluation_self_reference_depth_and_cycle() {
    assert!(evaluate_asrf_guard(&base_asrf()).is_ok());

    let mut s = base_asrf();
    s.evaluator = "p1".to_string();
    assert!(evaluate_asrf_guard(&s).is_err());

    let mut s = base_asrf();
    s.target_content_hash = "h1".to_string();
    assert!(evaluate_asrf_guard(&s).is_err());

    let mut s = base_asrf();
    s.depth = 4;
    assert!(evaluate_asrf_guard(&s).is_err());

    let mut s = base_asrf();
    s.edges.push(("b".to_string(), "a".to_string()));
    assert!(evaluate_asrf_guard(&s).is_err());
}

#[test]
fn quantum_reconciliation_topology_and_tower_forms() {
    assert!(quantum_weights_normalized(&[2, 3, 5], 10).unwrap_or(false));
    assert!(!quantum_weights_normalized(&[2, 3], 10).unwrap_or(true));
    assert!(quantum_weights_normalized(&[u64::MAX, 1], 1).is_err());

    let mut left = BTreeMap::new();
    left.insert("a".to_string(), 10);
    left.insert("b".to_string(), 20);
    let mut right = left.clone();
    assert!(ledgers_reconcile(&left, &right).is_empty());
    right.insert("b".to_string(), 21);
    assert_eq!(ledgers_reconcile(&left, &right), vec!["b".to_string()]);

    let carrier: BTreeSet<String> = ["x".to_string(), "y".to_string()].into_iter().collect();
    let indiscrete = vec![BTreeSet::new(), carrier.clone()];
    assert!(is_finite_topology(&carrier, &indiscrete));
    assert!(!is_finite_topology(&carrier, &[BTreeSet::new()]));

    assert!(tower_levels_ok(&[(0, 1), (1, 2), (2, 2)]));
    assert!(!tower_levels_ok(&[(0, 2), (1, 1)]));
    assert!(!tower_levels_ok(&[(1, 1)]));
    // Regression: u32::MAX must return false cleanly without overflowing.
    assert!(!tower_levels_ok(&[(u32::MAX, 1), (u32::MAX, 2)]));
}

#[test]
fn tower_parser_golden_corpus_and_render_roundtrip() {
    assert!(golden_corpus_ok());
    let parsed =
        parse_tower("nf.tower.base@1 < nf.tower.mid@2").unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(render_tower(&parsed), "nf.tower.base@1 < nf.tower.mid@2");
    assert!(parse_tower("").is_err());
    assert!(parse_tower("   ").is_err());
    assert!(parse_tower("bad_no_at").is_err());
    assert!(parse_tower("BAD@1").is_err());
    assert!(parse_tower("base@notanumber").is_err());
}

#[test]
fn ir_kernel_witnesses_and_scalar_lowering() {
    let spec = KernelSpec {
        fds: vec![(vec![0], 1)],
    };
    let rows = vec![
        vec!["a".to_string(), "x".to_string()],
        vec!["a".to_string(), "y".to_string()],
        vec!["b".to_string(), "x".to_string()],
    ];
    assert_eq!(evaluate_kernel(&spec, &rows), vec![(0, 0, 1)]);

    let carrier = vec!["x".to_string(), "y".to_string()];
    let mut p = BTreeMap::new();
    p.insert("x".to_string(), "c1".to_string());
    p.insert("y".to_string(), "c2".to_string());
    let mut q_fine = BTreeMap::new();
    q_fine.insert("x".to_string(), "f1".to_string());
    q_fine.insert("y".to_string(), "f2".to_string());
    let decoder = decode_from_finite(&carrier, &p, &q_fine).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(decoder.get("f1").map(String::as_str), Some("c1"));
    let mut q_bad = BTreeMap::new();
    q_bad.insert("x".to_string(), "same".to_string());
    q_bad.insert("y".to_string(), "same".to_string());
    assert!(decode_from_finite(&carrier, &p, &q_bad).is_err());
    assert!(decode_from_finite(&carrier, &p, &BTreeMap::new()).is_err());

    assert_eq!(lower_scalar(&ScalarTerm::Int(42)), "42");
    assert_eq!(parse_int_scalar("42").unwrap_or(0), 42);
    assert!(parse_int_scalar("42.0").is_err());
    assert!(parse_int_scalar("1e5").is_err());
}

#[test]
fn subsumption_lattice_dce_and_commutative_wiring_join() {
    let mut lat = SubsumptionLattice::default();
    lat.edges.insert(("bcnf".to_string(), "3nf".to_string()));
    lat.edges.insert(("3nf".to_string(), "2nf".to_string()));
    assert!(lat.subsumes("bcnf", "2nf"));
    assert!(lat.antisymmetry_violation(&["bcnf".to_string(), "3nf".to_string()]).is_none());
    let kept = lat.eliminate_dead_checks(&[
        "2nf".to_string(),
        "bcnf".to_string(),
        "3nf".to_string(),
    ]);
    assert_eq!(kept, vec!["bcnf".to_string()]);

    let mut cyclic = lat.clone();
    cyclic.edges.insert(("2nf".to_string(), "bcnf".to_string()));
    assert!(cyclic
        .antisymmetry_violation(&["bcnf".to_string(), "2nf".to_string()])
        .is_some());

    // Commutativity and 7-level ordering of join_canonical_terminals.
    assert_eq!(
        join_canonical_terminals(&[CanonicalTerminal::Quarantine, CanonicalTerminal::Repair]),
        CanonicalTerminal::Quarantine
    );
    assert_eq!(
        join_canonical_terminals(&[CanonicalTerminal::Repair, CanonicalTerminal::Quarantine]),
        CanonicalTerminal::Quarantine
    );
    assert_eq!(
        join_canonical_terminals(&[CanonicalTerminal::Preserve, CanonicalTerminal::Recompute]),
        CanonicalTerminal::Recompute
    );
    assert_eq!(
        join_canonical_terminals(&[CanonicalTerminal::Reject, CanonicalTerminal::Refuse]),
        CanonicalTerminal::Refuse
    );
    assert!(is_admitted_terminal(CanonicalTerminal::Quarantine));
    assert!(!is_admitted_terminal(CanonicalTerminal::Reject));

    let nodes = vec![
        WiringNode {
            name: "a".to_string(),
            terminal: CanonicalTerminal::Preserve,
        },
        WiringNode {
            name: "b".to_string(),
            terminal: CanonicalTerminal::Repair,
        },
    ];
    assert_eq!(evaluate_wiring_sequence(&nodes), CanonicalTerminal::Repair);
}
