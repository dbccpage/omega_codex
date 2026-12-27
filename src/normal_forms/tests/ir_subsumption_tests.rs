//! Falsifying tests for the 13-arrow NF-IR subsumption poset and dead-check
//! elimination (`NF-34`).

use normal_forms::ir::{
    canonical_subsumption_arrows, run_kernel_pipeline_with_dce, subsumes_contract,
    subsumes_kernel_spec, verify_subsumption_poset_laws, LawMode, NFKernelSpec, Row,
    SubsumptionArrow,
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
fn canonical_thirteen_arrows_satisfy_poset_laws_and_reject_cycles() {
    let arrows = canonical_subsumption_arrows();
    assert_eq!(arrows.len(), 13);
    let (ok, violations) = verify_subsumption_poset_laws(None);
    assert!(ok, "unexpected poset violations: {violations:?}");

    // Transitivity across classical and derivation chains.
    assert!(subsumes_contract("nf.classical.6nf", "nf.classical.0nf", None));
    assert!(subsumes_contract("nf.derivation.apnf", "nf.derivation.obnf", None));
    assert!(!subsumes_contract("nf.classical.3nf", "nf.classical.bcnf", None));
    assert!(!subsumes_contract("nf.classical.bcnf", "nf.derivation.obnf", None));

    // Self-loop rejected.
    let self_loop = vec![SubsumptionArrow::new("a", "a", "test", "loop")];
    let (loop_ok, _) = verify_subsumption_poset_laws(Some(&self_loop));
    assert!(!loop_ok);

    // 2-cycle violates antisymmetry.
    let cycle = vec![
        SubsumptionArrow::new("a", "b", "test", "f"),
        SubsumptionArrow::new("b", "a", "test", "g"),
    ];
    let (cyc_ok, cyc_v) = verify_subsumption_poset_laws(Some(&cycle));
    assert!(!cyc_ok);
    assert!(!cyc_v.is_empty());
}

#[test]
fn dce_elides_subsumed_passes_and_blocks_unsound_elision() {
    let stronger = NFKernelSpec::new("nf.classical.bcnf", "id", &["a", "b", "c"], &["a"], &["b", "c"]);
    let weaker = NFKernelSpec::new("nf.classical.3nf", "id", &["a", "b", "c"], &["a", "b"], &["c"]);
    let (sub_ok, _reason) = subsumes_kernel_spec(&stronger, &weaker, None);
    assert!(sub_ok);

    // Negative controls: key mismatch, mode mismatch, support floor relaxation,
    // larger dependent, or unsupported Other mode must NOT subsume.
    let diff_key = NFKernelSpec::new("nf.classical.3nf", "pk", &["a", "b", "c"], &["a"], &["b"]);
    assert!(!subsumes_kernel_spec(&stronger, &diff_key, None).0);

    let mut diff_mode = weaker.clone();
    diff_mode.law_mode = LawMode::RepresentationTransport;
    assert!(!subsumes_kernel_spec(&stronger, &diff_mode, None).0);

    let mut no_floor = stronger.clone();
    no_floor.require_support_floor = false;
    assert!(!subsumes_kernel_spec(&no_floor, &weaker, None).0);

    let mut other_mode = stronger.clone();
    other_mode.law_mode = LawMode::Other("custom".to_string());
    let mut other_weaker = weaker.clone();
    other_weaker.law_mode = LawMode::Other("custom".to_string());
    assert!(!subsumes_kernel_spec(&other_mode, &other_weaker, None).0);

    let valid_rows = vec![
        row(&[("id", json!("r0")), ("a", json!("1")), ("b", json!("x")), ("c", json!("m"))]),
        row(&[("id", json!("r1")), ("a", json!("2")), ("b", json!("y")), ("c", json!("n"))]),
    ];
    let with_dce = run_kernel_pipeline_with_dce(&[stronger.clone(), weaker.clone()], &valid_rows, true, None);
    assert!(with_dce.admitted);
    assert_eq!(with_dce.input_pass_count, 2);
    assert_eq!(with_dce.executed_pass_count, 1);
    assert_eq!(with_dce.elided_pass_count, 1);
    assert_eq!(with_dce.final_terminal, "Preserve");
    assert!(!with_dce.authorized);
    assert_eq!(with_dce.authority_effect, "None");

    let no_dce = run_kernel_pipeline_with_dce(&[stronger.clone(), weaker.clone()], &valid_rows, false, None);
    assert_eq!(no_dce.executed_pass_count, 2);
    assert_eq!(no_dce.elided_pass_count, 0);

    // Violating stronger pass stops fail-closed without executing subsequent pass.
    let bad_rows = vec![
        row(&[("id", json!("r0")), ("a", json!("1")), ("b", json!("x")), ("c", json!("m"))]),
        row(&[("id", json!("r1")), ("a", json!("1")), ("b", json!("y")), ("c", json!("m"))]),
    ];
    let fail_rec = run_kernel_pipeline_with_dce(&[stronger, weaker], &bad_rows, true, None);
    assert!(!fail_rec.admitted);
    assert_eq!(fail_rec.executed_pass_count, 1);
    assert_eq!(fail_rec.elided_pass_count, 0);
    assert_eq!(fail_rec.final_terminal, "Reject");
}
