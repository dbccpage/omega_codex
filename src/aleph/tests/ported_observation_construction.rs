//! Ported observation/construction witness and capped subsemiring tests.
//!
//! `AuthorityEffect: None`.

use aleph::observation_construction::{
    decide_membership, existence_answers, kernel_of_values, numerical_answers,
    rational_span_equal, round5_regression, same_kernel, scaled_kernel_agrees, union_closure,
    visible_equality_counts, Round5RegressionReport, Vector,
};
use std::collections::BTreeSet;

fn u_fam() -> Vec<Vector> {
    vec![vec![1, 0, 0], vec![0, 1, 0], vec![0, 0, 1]]
}

fn v_fam() -> Vec<Vector> {
    vec![vec![2, 0, 0], vec![0, 2, 0], vec![0, 0, 2]]
}

fn pair_fam() -> Vec<Vector> {
    vec![vec![1, 1, 0], vec![1, 0, 1]]
}

#[test]
fn test_u_and_v_share_both_readouts() {
    let u = u_fam();
    let v = v_fam();
    assert!(rational_span_equal(&u, &v).unwrap());
    let expected: BTreeSet<u64> = (0..8).collect();
    assert_eq!(union_closure(&u), expected);
    assert_eq!(union_closure(&v), expected);
}

#[test]
fn test_unit_is_constructible_from_u_and_not_from_v() {
    let u = u_fam();
    let v = v_fam();
    let unit = vec![0, 1, 0];

    let admitted = decide_membership(&u, &unit).unwrap();
    let refused = decide_membership(&v, &unit).unwrap();
    assert!(admitted.member);
    assert_eq!(admitted.expression.as_deref(), Some("g1:010"));
    assert!(!refused.member);
    assert!(!refused.closed_set.contains(&unit));
    assert_eq!(refused.state_bound, 12);
    assert!(refused.closed_set.len() <= 12);
    assert!(refused
        .closed_set
        .iter()
        .all(|vec| vec[0] <= 1 && vec[1] <= 2 && vec[2] <= 1));
}

#[test]
fn test_v_stays_on_one_parity() {
    let same = |v: &[u64]| v[0] % 2 == v[1] % 2 && v[1] % 2 == v[2] % 2;
    assert!(same(&[0, 0, 0]));
    assert!(same(&[1, 1, 1]));
    for v in v_fam() {
        assert!(same(&v));
    }
    assert!(!same(&[0, 1, 0]));
}

#[test]
fn test_product_builds_a_test_the_readings_do_not_recover() {
    let pair = pair_fam();
    let built_vec = vec![1, 0, 0];
    let built = decide_membership(&pair, &built_vec).unwrap();
    assert!(built.member);
    assert_eq!(built.expression.as_deref(), Some("(g0:110 ⊙ g1:101)"));

    let left = vec![1, 0, 0];
    let right = vec![0, 1, 1];
    assert_eq!(numerical_answers(&pair, &left).unwrap(), vec![1, 1]);
    assert_eq!(numerical_answers(&pair, &right).unwrap(), vec![1, 1]);
    assert_eq!(existence_answers(&pair, &left).unwrap(), vec![1, 1]);
    assert_eq!(existence_answers(&pair, &right).unwrap(), vec![1, 1]);

    let bfam = vec![built_vec];
    assert_ne!(
        numerical_answers(&bfam, &left).unwrap(),
        numerical_answers(&bfam, &right).unwrap()
    );
    assert_ne!(
        existence_answers(&bfam, &left).unwrap(),
        existence_answers(&bfam, &right).unwrap()
    );
}

#[test]
fn test_hidden_bit_changes_counts_and_preserves_the_kernel() {
    let visible = visible_equality_counts(0).unwrap();
    let hidden = visible_equality_counts(1).unwrap();
    assert_eq!(visible, (1, 0, 0, 1));
    assert_eq!(hidden, (2, 0, 0, 2));
    assert_ne!(visible, hidden);

    let vis_slice = [visible.0, visible.1, visible.2, visible.3];
    let hid_slice = [hidden.0, hidden.1, hidden.2, hidden.3];
    assert!(scaled_kernel_agrees(&vis_slice, 2).unwrap());
    assert_eq!(kernel_of_values(&vis_slice), kernel_of_values(&hid_slice));
}

#[test]
fn test_round5_receipt() {
    let receipt = round5_regression().unwrap();
    assert_eq!(
        receipt,
        Round5RegressionReport {
            families: 128,
            ordered_family_comparisons_per_readout: 16384,
            box_size: 125,
            count_w: 55,
            count_u: 125,
            count_v: 35,
        }
    );
}

#[test]
fn test_degenerate_empty_and_zero_rref() {
    assert!(rational_span_equal(&[], &[]).unwrap());
    assert!(rational_span_equal(&[vec![0, 0]], &[]).unwrap());
    assert!(rational_span_equal(&[vec![0, 0], vec![1, 0]], &[vec![2, 0]]).unwrap());
    assert!(!rational_span_equal(&[vec![1, 0]], &[vec![0, 1]]).unwrap());
}

#[test]
fn test_degenerate_empty_width_membership() {
    let decision = decide_membership(&[], &[]).unwrap();
    assert!(decision.member);
    assert_eq!(decision.state_bound, 1);
}

#[test]
fn test_degenerate_constant_readouts() {
    let points = vec![vec![0, 0], vec![1, 2], vec![3, 0]];
    assert!(same_kernel(numerical_answers, &[vec![0, 0]], &[], &points).unwrap());
    assert!(same_kernel(existence_answers, &[vec![0, 0]], &[], &points).unwrap());
    assert_eq!(union_closure(&[]), BTreeSet::from([0]));
    assert_eq!(union_closure(&[vec![0, 0]]), BTreeSet::from([0]));
}
