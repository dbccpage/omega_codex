//! Ninth discharge call.
//!
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Task: compare the joint renaming walk at totals 7 and 8 with the closed form.
//! Comparison class: `relation_orbit_counts` for two terms and two relations.
//! Cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`,
//! evaluated by `two_term_count`.
//! This count is not a minimum. `two_term_orbits` is a different count and is not called.
//! This module does not reimplement the walk.

pub fn discharge_ninth() {
    let orbits = crate::h3_accounts::relation_orbit_counts(2, 8, 2);
    let at_seven = crate::h3_accounts::two_term_count(7);
    let at_eight = crate::h3_accounts::two_term_count(8);
    assert_eq!(orbits.len(), 9);
    assert_eq!(orbits[7], at_seven);
    assert_eq!(orbits[8], at_eight);
    assert_eq!(at_seven, 1716);
    assert_eq!(at_eight, 3235);
}
