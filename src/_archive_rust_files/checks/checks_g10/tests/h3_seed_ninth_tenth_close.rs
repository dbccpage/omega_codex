//! Performed close for seeds ninth and tenth.
//!
//! Pin `H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Sources: `paper/ninth/paper.md` (D11), `paper/tenth/paper.md` (D12),
//! `fm/lean/WitnessedDifference/H3SeedNinthTenth.lean`,
//! `evidence/ninth/counts.csv`, `evidence/tenth/tagged.json`,
//! `code/rust/src/checks/checks_g10/src/h3_accounts.rs`.
//!
//! Ninth task: compare the shipped joint-renaming walk with the two-term closed form
//! through total 8.
//! Ninth comparison class: lex-least representatives against the Burnside average,
//! for two terms and two relations.
//! Ninth cost measure: `(C(t + 7, 7) + (C(t / 2 + 3, 3) when t is even, else 0)) / 2`.
//! Not a minimum. Not `two_term_orbits`.
//!
//! Tenth task: reach the one-term clearable tag from the empty nothing-left start.
//! Tenth comparison class: tagged steps whose outgoing tag is the outcome of the step.
//! Tenth cost measure: the number of tagged steps. The minimum is 3.
//! Nothing-left on the one-term state costs 1.
//! OWE-36 is not discharged.

use checks_g10::h3_accounts as a;
use checks_g10::h3_close_ninth_tenth as close;

#[test]
fn ninth_walk_matches_closed_form_and_not_the_l1_reversal() {
    let one = a::relation_orbit_counts(1, 10, 2);
    let orbits = a::relation_orbit_counts(2, 8, 2);
    let burnside = a::relation_burnside_counts(2, 8, 2);
    assert_eq!(orbits, burnside);
    assert_eq!(one, a::relation_burnside_counts(1, 10, 2));

    for t in 0..=10 {
        assert_eq!(one[t], (t as u64) + 1, "one term has a trivial renaming group");
    }
    for t in 0..=8 {
        assert_eq!(orbits[t], a::two_term_count(t as u64), "total {t}");
        assert_eq!(orbits[t], close::two_term_closed_form(t as u64), "total {t}");
    }

    assert_eq!(a::two_term_count(7), 1716);
    assert_eq!(close::two_term_closed_form(7), 1716);
    assert_eq!(a::two_term_count(8), 3235);
    assert_eq!(close::two_term_closed_form(8), 3235);
    assert_eq!((a::comb_u64(15, 7) + a::comb_u64(7, 3)) / 2, 3235);
    assert_eq!(a::comb_u64(15, 7) / 2, 3217);
    assert_ne!(a::comb_u64(15, 7) / 2, orbits[8]);
    assert_ne!(a::comb_u64(15, 7) / 2 + a::comb_u64(7, 3) / 2, orbits[8]);

    let l1_at_two = a::two_term_orbits(2);
    assert_eq!(l1_at_two, 18, "twenty-fourth L1 reversal at total 2");
    assert_eq!(a::two_term_count(2), 20, "ninth two-relation count at total 2");
    assert_eq!(orbits[2], a::two_term_count(2));
    assert_ne!(l1_at_two as u64, orbits[2]);

    for r in 0..=10 {
        let mut count = u64::from(r == 0);
        if r >= 1 {
            count += one[r - 1];
        }
        if r >= 2 {
            count += orbits[r - 2];
        }
        assert_eq!(count, close::round_at_most_two(r as u64));
    }
}

#[test]
fn tenth_tagged_clearable_costs_three_and_nothing_left_costs_one() {
    let start = close::start();
    let nothing = close::one_term_nothing();
    let clear = close::one_term_clearable();
    assert_ne!(nothing, clear);
    assert_eq!(close::tagged_distance(&start, &nothing, 3), Some(1));
    assert_eq!(close::tagged_distance(&start, &clear, 3), Some(3));
    assert_ne!(close::tagged_distance(&start, &clear, 3), Some(1));

    let ball = close::tagged_ball(&start, 2);
    assert_eq!(ball[&nothing], 1);
    assert!(!ball.contains_key(&clear));
    for (st, d) in &ball {
        assert_eq!(st.tag, close::Tag::NothingLeft, "depth {d} still carries nothing-left");
    }

    let uncleared = close::cross_assertion_identify();
    assert_eq!(uncleared.tag, close::Tag::Uncleared);
    assert_eq!(uncleared.n, 1);
    assert_ne!(uncleared.tag, close::Tag::Clearable);
}
