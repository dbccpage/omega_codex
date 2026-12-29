//! Tests for the check_certificate_refusal module (cancellation certificate criterion
//! against an independent pairing search). FINITE_COMPUTATION on declared bounds.

use checks_g07::check_certificate_refusal as ccr;

const WEDGE: [i64; 6] = [-2, -2, -1, 2, 2, 2];

fn disagreements(crit: &dyn Fn(&[i64]) -> bool, lists: &[Vec<i64>], brute: &dyn Fn(&[i64]) -> bool) -> Vec<Vec<i64>> {
    lists.iter().filter(|x| crit(x) != brute(x)).cloned().collect()
}

fn count(c: &std::collections::BTreeMap<i64, usize>, v: i64) -> usize {
    c.get(&v).copied().unwrap_or(0)
}

#[test]
fn control_certificate_exhibited_and_verified() {
    let control = [3, -3, 1, 1, -2, 2, 0];
    let (pairs, residual) = ccr::find_certificate(&control).expect("certificate");
    assert!(ccr::verify_certificate(&control, &pairs, &residual));
    assert!(ccr::criterion(&control));
}

#[test]
fn refusal_two_one_one() {
    assert_eq!([2, -1, -1].iter().sum::<i64>(), 0);
    assert!(!ccr::brute_force(&[2, -1, -1]));
    assert!(!ccr::criterion(&[2, -1, -1]));
}

#[test]
fn refusal_wedge() {
    assert_eq!(WEDGE.iter().sum::<i64>(), 1);
    assert!(!ccr::brute_force(&WEDGE));
    assert!(!ccr::criterion(&WEDGE));
}

#[test]
fn agreement_length_five() {
    let res = ccr::agreement_census(5);
    assert_eq!(res.lists, 3125);
    assert_eq!(res.disagreements, 0);
    assert_eq!(res.certified + res.refused, 3125);
}

#[test]
fn agreement_length_six_matches_computed_split() {
    let res = ccr::agreement_census(6);
    assert_eq!(res.lists, 15625);
    assert_eq!(res.disagreements, 0);
    assert_eq!((res.certified, res.refused), (11301, 4324));
}

#[test]
fn corrupted_certificate_rejected() {
    let control = [3, -3, 1, 1, -2, 2, 0];
    assert!(!ccr::verify_certificate(&control, &[(3, -2), (-3, 2)], &[1, 1, 0]));
    assert!(!ccr::verify_certificate(&control, &[(3, -3)], &[1, 1, -2, 2, 0]));
    assert!(!ccr::verify_certificate(&[0, 0], &[(0, 0)], &[]));
    assert!(!ccr::verify_certificate(&[1, -1], &[(1, -1)], &[5]));
}

#[test]
fn wrong_total_zero_criterion_disagrees() {
    assert!(ccr::wrong_total_zero_or_single_signed(&[2, -1, -1]));
    assert!(!ccr::brute_force(&[2, -1, -1]));
    assert!(!disagreements(&ccr::wrong_total_zero_or_single_signed, &ccr::all_lists(5), &ccr::brute_force).is_empty());
}

#[test]
fn wrong_any_side_criterion_disagrees() {
    assert!(ccr::wrong_per_magnitude_any_side(&WEDGE));
    assert!(!ccr::brute_force(&WEDGE));
    assert!(!disagreements(&ccr::wrong_per_magnitude_any_side, &ccr::all_lists(5), &ccr::brute_force).is_empty());
}

#[test]
fn mutant_strict_domination_caught() {
    let strict = |items: &[i64]| {
        let counts = ccr::counter(items);
        let mags = ccr::magnitudes(items);
        [1i64, -1].iter().any(|&o| mags.iter().all(|&m| count(&counts, o * m) > count(&counts, -o * m)))
    };
    assert!(!disagreements(&strict, &ccr::all_lists(5), &ccr::brute_force).is_empty());
}

#[test]
fn mutant_one_orientation_only_caught() {
    assert!(!disagreements(&|x| ccr::dominated(x, 1), &ccr::all_lists(5), &ccr::brute_force).is_empty());
}

#[test]
fn mutant_both_orientations_required_caught() {
    let both = |x: &[i64]| ccr::dominated(x, 1) && ccr::dominated(x, -1);
    assert!(!disagreements(&both, &ccr::all_lists(5), &ccr::brute_force).is_empty());
}

#[test]
fn mutant_verifier_without_residual_test_caught() {
    let no_residual_test = |items: &[i64], pairs: &[(i64, i64)], residual: &[i64]| {
        let mut flat: Vec<i64> = pairs.iter().flat_map(|&(x, y)| [x, y]).collect();
        flat.extend_from_slice(residual);
        pairs.iter().all(|&(x, y)| y == -x && x != 0) && ccr::counter(&flat) == ccr::counter(items)
    };
    let bad = disagreements(&ccr::criterion, &ccr::all_lists(4), &|x| ccr::brute_force_with(x, &no_residual_test));
    assert!(!bad.is_empty());
}

#[test]
fn row_census_smallest_refusal() {
    let rc = ccr::row_census();
    let s = rc.smallest_refusal.expect("a refusing row");
    assert_eq!(s.n, 3);
    assert_eq!(s.terms, vec![2, -1, -1]);
    assert_eq!(rc.short_row_disagreements, 0);
}

#[test]
fn row_census_counts() {
    let rc = ccr::row_census();
    assert_eq!(rc.families, 150);
    assert_eq!(rc.families_two_or_more_magnitudes, 54);
    assert_eq!(rc.refusals, 29);
    assert_eq!(rc.refusing_rows_decided_by_search, 29);
    assert_eq!(rc.short_row_disagreements, 0);
}

#[test]
fn main_returns_zero() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_certificate_refusal")).output().expect("run the binary");
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).trim_end().ends_with("PASS"));
}
