//! Performed witnessing for seeds twenty-fourth and twenty-fifth.
//! The L1 series is `checks_g10::h3_accounts`. The cone rank is
//! `checks_g10::h3_close_twentyfifth`. This file only calls those walks.
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Filled-mark cost, told-iff, and DER-98's general-table cone are not rechecked.

use checks_g10::h3_accounts::{
    excess_at, glue_name, id_both, id_either, id_never, pair_count, record_of, supported_two_term,
    two_term_orbits, ways,
};
use checks_g10::h3_close_twentyfifth::{
    all_triple_rank, cone_rank, cone_rank_without_012, cone_row_count, note_formula,
};

#[test]
fn two_term_computation_supports_the_rust_series() {
    let mut enumerated = Vec::new();
    for t in 0..=6 {
        let orbits = two_term_orbits(t as i64);
        assert_eq!(orbits, supported_two_term(t) as i64, "recurrence at {t}");
        assert_eq!(i128::from(orbits), note_formula(t), "closed form at {t}");
        enumerated.push(orbits);
    }
    let supported = [1, 4, 18, 44, 100, 180];
    let reading_note = [1, 4, 18, 44, 92, 170];
    assert_eq!(&enumerated[..6], &supported);
    assert_ne!(&enumerated[..6], &reading_note);
    assert_eq!((ways(4, 4) - ways(2, 2)) / 2, 92);
    assert_eq!((ways(4, 4) + ways(2, 2)) / 2, 100);
    assert_eq!(note_formula(5), 180);
}

#[test]
fn cone_rank_is_the_binomial_minimum() {
    for n in 2..=6 {
        let target = pair_count((n as u32) - 1) as usize;
        assert_eq!(all_triple_rank(n), target, "all triples at {n}");
        assert_eq!(cone_rank(n), target, "cone at {n}");
        assert_eq!(cone_row_count(n), target);
        if n >= 3 {
            assert_eq!(cone_rank_without_012(n), Some(target - 1), "cone minus one at {n}");
        }
    }
}

#[test]
fn reading_c_i3_keeps_a_bystander_and_clears_the_merge() {
    let both = |x: u32| x == 0 || x == 1;
    let one = |x: u32| x == 0;
    let bystander = |x: u32| x == 2;
    let merged = glue_name(2, 0, 1, 0);
    assert!(id_either(2, 0, 1, merged, &both));
    assert!(id_both(2, 0, 1, merged, &both));
    assert!(!id_never(2, 0, 1, merged, &both));
    assert!(id_either(2, 0, 1, merged, &one));
    assert!(!id_both(2, 0, 1, merged, &one));
    assert!(!id_never(2, 0, 1, merged, &one));
    assert!(id_never(3, 0, 1, glue_name(3, 0, 1, 2), &bystander));
    assert!(!id_never(3, 0, 1, glue_name(3, 0, 1, 0), &bystander));
}

#[test]
fn records_do_not_show_which_terms_keep_the_state() {
    let r = true;
    let s = false;
    let loop_a = [(r, 0, 0)];
    let arb_a = [(r, 0, 1)];
    assert_eq!(record_of(2, &loop_a), (2, 1, 0));
    assert_eq!(record_of(2, &arb_a), (2, 1, 0));
    assert_eq!(excess_at(&loop_a, 0, 0), 1);
    assert_eq!(excess_at(&arb_a, 0, 0) + excess_at(&arb_a, 1, 1), 0);
    assert_eq!(excess_at(&arb_a, 0, 1) + excess_at(&arb_a, 1, 0), 1);

    let loop_asb = [(r, 0, 0), (s, 0, 1)];
    let arc_three = [(r, 0, 1), (s, 1, 0)];
    let w_loop = [(r, 0, 0), (s, 1, 1)];
    let w_pair = [(r, 0, 1), (s, 1, 2)];
    assert_eq!(record_of(3, &loop_asb), (3, 1, 1));
    assert_eq!(record_of(3, &arc_three), (3, 1, 1));
    assert_eq!(record_of(3, &w_loop), (3, 1, 1));
    assert_eq!(record_of(3, &w_pair), (3, 1, 1));
    assert_eq!(excess_at(&w_loop, 0, 0), 1);
    assert_eq!(excess_at(&w_pair, 0, 0) + excess_at(&w_pair, 1, 1) + excess_at(&w_pair, 2, 2), 0);
    assert_eq!(excess_at(&w_pair, 0, 1) + excess_at(&w_pair, 1, 0), 1);
    assert_eq!(
        excess_at(&arc_three, 0, 1) + excess_at(&arc_three, 1, 2) + excess_at(&arc_three, 2, 0),
        1
    );
}
