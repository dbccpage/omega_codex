//! Slice 3 falsifying tests: domain forms, tower grammar/parser/golden
//! corpus, and the NF-IR kernel/lowering/subsumption/wiring compiler.
//! Invariant: ASRF self-reference refuses; the finite decoder succeeds
//! exactly when the finer projection refines the coarser one on the carrier.

use normal_forms::domain::forms::{
    evaluate_asrf_guard, has_directed_cycle, is_finite_topology, ledgers_reconcile,
    quantum_weights_normalized, tower_levels_ok, AsrfStep,
};
use normal_forms::ir::{
    decode_from_finite, evaluate_kernel, join_canonical_terminals, lower_scalar, parse_int_scalar,
    KernelSpec, ScalarTerm, SubsumptionLattice,
};
use normal_forms::tower::{golden_corpus_ok, parse_tower, render_tower};
use std::collections::{BTreeMap, BTreeSet};

fn asrf_step() -> AsrfStep {
    AsrfStep {
        producer: "p1".to_string(),
        evaluator: "e1".to_string(),
        caller_hash: "h1".to_string(),
        target_content_hash: "h2".to_string(),
        depth: 2,
        max_depth: 4,
        edges: vec![("a".to_string(), "b".to_string())],
    }
}

#[test]
fn asrf_guard_refuses_self_evaluation_self_reference_depth_and_cycle() {
    // Invariant: each ASRF term, when broken, forces a refusal.
    assert!(evaluate_asrf_guard(&asrf_step()).is_ok());
    let mut s = asrf_step();
    s.evaluator = s.producer.clone();
    assert!(evaluate_asrf_guard(&s).is_err());
    let mut s = asrf_step();
    s.target_content_hash = s.caller_hash.clone();
    assert!(evaluate_asrf_guard(&s).is_err());
    let mut s = asrf_step();
    s.depth = 99;
    assert!(evaluate_asrf_guard(&s).is_err());
    let mut s = asrf_step();
    s.edges = vec![
        ("a".to_string(), "b".to_string()),
        ("b".to_string(), "a".to_string()),
    ];
    assert!(has_directed_cycle(&s.edges));
    assert!(evaluate_asrf_guard(&s).is_err());
}

#[test]
fn quantum_reconciliation_topology_and_tower_forms() {
    // Invariant: exact integer normalization, per-key reconciliation diffs,
    // finite topology closure, and tower level monotonicity.
    assert!(quantum_weights_normalized(&[1, 2, 3], 6).unwrap_or(false));
    assert!(!quantum_weights_normalized(&[1, 2], 6).unwrap_or(false));

    let mut left = BTreeMap::new();
    left.insert("a".to_string(), 5);
    left.insert("b".to_string(), 3);
    let mut right = left.clone();
    right.insert("b".to_string(), 4);
    assert_eq!(ledgers_reconcile(&left, &right), vec!["b".to_string()]);
    assert!(ledgers_reconcile(&left, &left).is_empty());

    let carrier: BTreeSet<String> = ["x".to_string()].into_iter().collect();
    let fam = vec![BTreeSet::new(), carrier.clone()];
    assert!(is_finite_topology(&carrier, &fam));
    assert!(!is_finite_topology(
        &carrier,
        std::slice::from_ref(&carrier)
    ));

    assert!(tower_levels_ok(&[(0, 1), (1, 2), (2, 2)]));
    assert!(!tower_levels_ok(&[(0, 2), (1, 1)]));
    assert!(!tower_levels_ok(&[(1, 1)]));
}

#[test]
fn tower_parser_golden_corpus_and_render_roundtrip() {
    // Invariant: golden corpus parses; render(parse(x)) == x; bad levels refuse.
    assert!(golden_corpus_ok());
    let levels = parse_tower("nf.tower.base@1 < nf.tower.top@3").unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(levels.len(), 2);
    assert_eq!(render_tower(&levels), "nf.tower.base@1 < nf.tower.top@3");
    assert!(parse_tower("nf.tower.base").is_err());
    assert!(parse_tower("Bad Form@1").is_err());
    assert!(parse_tower("nf.tower.base@x").is_err());
}

#[test]
fn ir_kernel_witnesses_and_scalar_lowering() {
    // Invariant: the kernel reports exactly the violating row pairs; integer
    // lowering refuses fractional markers.
    let spec = KernelSpec {
        key_field: 0,
        fds: vec![(vec![0], 1)],
    };
    let rows = vec![
        vec!["a".to_string(), "x".to_string()],
        vec!["a".to_string(), "y".to_string()],
        vec!["b".to_string(), "x".to_string()],
    ];
    assert_eq!(evaluate_kernel(&spec, &rows), vec![(0, 0, 1)]);
    assert_eq!(lower_scalar(&ScalarTerm::Int(-42)), "-42");
    assert_eq!(parse_int_scalar("123").unwrap_or(0), 123);
    assert!(parse_int_scalar("1.5").is_err());
    assert!(parse_int_scalar("1e3").is_err());
}

#[test]
fn decode_from_finite_soundness_and_refinement_refusal() {
    // Invariant: decode succeeds iff q refines p on every carrier element.
    let carrier = vec!["x".to_string(), "y".to_string(), "z".to_string()];
    let mut p = BTreeMap::new();
    p.insert("x".to_string(), "A".to_string());
    p.insert("y".to_string(), "A".to_string());
    p.insert("z".to_string(), "B".to_string());
    let mut q = BTreeMap::new();
    q.insert("x".to_string(), "A1".to_string());
    q.insert("y".to_string(), "A2".to_string());
    q.insert("z".to_string(), "B1".to_string());
    let decoder = decode_from_finite(&carrier, &p, &q).unwrap_or_else(|e| panic!("{e}"));
    assert_eq!(decoder.get("A1"), Some(&"A".to_string()));
    assert_eq!(decoder.get("B1"), Some(&"B".to_string()));
    // Negative control: q merging x and z, which p separates, refuses.
    q.insert("z".to_string(), "A1".to_string());
    assert!(decode_from_finite(&carrier, &p, &q).is_err());
    // Negative control: a missing projection refuses.
    q.remove("z");
    assert!(decode_from_finite(&carrier, &p, &q).is_err());
}

#[test]
fn subsumption_lattice_laws_dce_and_wiring_join() {
    // Invariant: subsumption is reflexive/transitive; DCE keeps only
    // non-subsumed checks; a 2-cycle is an antisymmetry violation; wiring
    // joins refuse non-admitted terminals.
    let mut lat = SubsumptionLattice::default();
    lat.edges.insert(("a".to_string(), "b".to_string()));
    lat.edges.insert(("b".to_string(), "c".to_string()));
    assert!(lat.subsumes("a", "a"));
    assert!(lat.subsumes("a", "c"));
    assert!(!lat.subsumes("c", "a"));
    let checks = vec![
        "a".to_string(),
        "b".to_string(),
        "c".to_string(),
        "d".to_string(),
    ];
    assert_eq!(
        lat.eliminate_dead_checks(&checks),
        vec!["a".to_string(), "d".to_string()]
    );
    assert!(lat.antisymmetry_violation(&checks).is_none());
    lat.edges.insert(("c".to_string(), "a".to_string()));
    assert!(lat.antisymmetry_violation(&checks).is_some());

    assert_eq!(
        join_canonical_terminals(&["Preserve".to_string(), "Repair".to_string()])
            .unwrap_or_else(|e| panic!("{e}")),
        "Repair"
    );
    assert!(join_canonical_terminals(&["Refuse".to_string()]).is_err());
}
