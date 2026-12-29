//! Performed check for the third discharge.
//!
//! Pin: `github.com/dbccpage/H3V7N5QF` commit `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Pin paths: `lean4/Third/Answers.lean`, `lean4/Third/Contain.lean`, `lean4/Third/Step.lean`,
//! `paper/third/claim_ledger.md`.

#[test]
fn discharge_third_runs() {
    checks_g10::h3_discharge_third::discharge_third();
}

#[test]
fn discharge_third_perm_anchor_split() {
    use checks_g10::h3_discharge_third as d;
    let start = d::g0();
    let swapped = d::perm_rec(&start);
    assert_eq!(d::perm_marks(&start.terms).len(), start.terms.len());
    assert_eq!(d::swap01(2), 2);
    assert_eq!(swapped.terms, vec![1, 0]);
    assert_eq!(swapped.asserts, vec![(1, 0)]);
    assert_eq!(
        swapped.terms.len() + swapped.asserts.len(),
        start.terms.len() + start.asserts.len()
    );
    let next = d::add_term(&start, 2);
    assert_eq!(d::anchor_size(), 3);
    assert_eq!(start.terms.len() + start.asserts.len(), d::anchor_size());
    assert_eq!(d::fewest_changes_add_term(), 1);
    assert_eq!(
        d::fewest_changes_add_term(),
        next.terms.len() + next.asserts.len() - (start.terms.len() + start.asserts.len())
    );
    assert_eq!(d::destroyed(&start), 0);
    assert_eq!(d::destroyed(&next), 0);
    assert!(d::split_mono_add_term());
    assert_eq!(d::classes(&start), start.terms.len());
    assert!(start.terms.len() <= next.terms.len());
}
