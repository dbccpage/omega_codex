//! Tests for the rung 6 presentation-identity census (port of the PR's Python tests).
//! FINITE_COMPUTATION at the census bounds.
use checks_g08::presentation_identity_census as c;

#[test]
fn run_passes_with_reviewed_counts() {
    let lines = c::run(&c::EXPECTED).expect("census");
    assert!(lines.iter().any(|l| l == "n=3 m=2 presentations=522 rigid=420 classes=55 max_aut=6"));
}

#[test]
fn xor_has_two_automorphisms() {
    assert_eq!(c::automorphisms(2, 2, &c::xor_pres()).len(), 2);
}

#[test]
fn flat_and_xor_not_isomorphic() {
    assert!(!c::isomorphic(2, 2, &c::flat_pres(), &c::xor_pres()));
}

#[test]
fn relabelled_xor_is_isomorphic() {
    let q = c::image(2, &c::xor_pres(), &[1, 0], &[0, 1]);
    assert!(c::isomorphic(2, 2, &c::xor_pres(), &q));
}

#[test]
fn unlawful_table_refused() {
    assert!(!c::lawful(2, &[0, 0, 1, 0], &[0].into_iter().collect()));
}

#[test]
fn mutated_expected_count_is_caught() {
    let mut bad = c::EXPECTED;
    bad[4].1 = (20, 9, 8, 2);
    assert!(c::run(&bad).is_err());
}

#[test]
fn heap_permutations_are_all_distinct() {
    let p = c::permutations(4);
    let set: std::collections::BTreeSet<_> = p.iter().cloned().collect();
    assert_eq!((p.len(), set.len()), (24, 24));
}
