//! Performed checks for the remaining H3 archive seeds.
//!
//! Each assertion calls `checks_g10::h3_accounts`. The count on the left is
//! the walk or the recurrence. Pin `dbccpage/H3V7N5QF` at
//! `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.

use checks_g10::h3_accounts as a;
use std::collections::BTreeSet;

#[test]
fn base_answer_table_separates_the_two_anchors_from_the_loop() {
    let zero = a::base_answers_at(0);
    let one = a::base_answers_at(1);
    assert_eq!(zero.len(), 2);
    assert!(zero.contains(&a::BaseOrbit::GivenA));
    assert!(zero.contains(&a::BaseOrbit::GivenB));
    assert_ne!(a::BaseOrbit::GivenA, a::BaseOrbit::GivenB);
    assert_eq!(a::base_cost(a::BaseOrbit::GivenA), a::base_cost(a::BaseOrbit::GivenB));
    assert_eq!(one, vec![a::BaseOrbit::Looped]);
    assert_eq!(a::base_cost(a::BaseOrbit::Looped), 1);
}

#[test]
fn second_rename_returns_only_on_the_second_swap() {
    let arb = (0u32, 1u32);
    let once = a::edge_image(arb);
    assert_ne!(once, arb);
    assert_eq!(a::edge_image(once), arb);
}

#[test]
fn third_missing_mark_blocks_containment() {
    let writing = [0u32, 1];
    let later = [2, 0, 1];
    assert!(a::writing_contains(&writing, &later));
    assert!(!a::writing_contains(&[0, 1, 2], &writing));
    assert_eq!(later.len(), writing.len() + 1);
}

#[test]
fn fourth_closed_form_matches_the_indexed_writings() {
    let mut results = 0u128;
    for r in 0..=100 {
        let ordered = a::fourth_ordered_set(r);
        let free = a::fourth_free_set(r);
        let bra = a::fourth_free_bra_set(r);
        assert_eq!(ordered.len() as u128, a::fourth_ordered(r));
        assert_eq!(free.len() as u128, a::fourth_free(r));
        assert_eq!(bra.len() as u128, a::fourth_free_bra(r));
        assert_eq!(a::fourth_free(r) + a::fourth_free_bra(r), r + 2);
        assert!(bra.iter().all(|(x, y)| *x >= 1 && *y >= 1));
        assert!(free.iter().any(|(x, y)| *x == 0 || *y == 0));
        let image: BTreeSet<_> = (0..=r).map(|i| a::fourth_canon(1 + i, r - i + 1)).collect();
        assert_eq!(image, bra);
        results += a::fourth_ordered(r);
    }
    assert_eq!(results, a::fourth_result_sum(100));
    assert_eq!(a::fourth_result_sum(100), 101 * 102 / 2);
}

#[test]
fn ninth_orbit_walk_matches_the_closed_form_past_the_shipped_bound() {
    let orbits = a::relation_orbit_counts(2, 8, 2);
    let burnside = a::relation_burnside_counts(2, 8, 2);
    assert_eq!(orbits, burnside);
    for t in 0..=8 {
        assert_eq!(orbits[t], a::two_term_count(t as u64), "total {t}");
    }
    assert_ne!(a::comb_u64(15, 7) / 2, orbits[8]);
    assert_ne!(a::two_term_orbits(2) as u64, orbits[2]);
}

#[test]
fn eighth_cost_factors_through_the_r_part() {
    let given = a::Eighth { n: 2, b: 1, loops: 0, arb: 1, other_r: 0, s_count: 0 };
    assert_eq!(a::eighth_cost(given), 3);
    assert_eq!(a::eighth_lost(given), 0);
    for s_count in 0..4 {
        for loops in 0..3 {
            for arb in 0..3 {
                let g = a::Eighth { n: 2, b: 0, loops, arb, other_r: 1, s_count };
                let part = a::eighth_r_part(g);
                assert_eq!(a::eighth_cost(g), a::eighth_cost(part) + g.s_count);
                assert_eq!(part.b, g.b);
                assert_eq!(part.s_count, 0);
            }
        }
    }
    assert_eq!(a::glue_name(2, 0, 1, 1), 0);
    assert_eq!(a::glue_name(3, 0, 2, 1), 1);
}

#[test]
fn sixteenth_one_term_fragment_has_sixteen_pairs() {
    let states = a::one_term_states();
    assert!(states.iter().all(|s| a::one_term_n(*s) <= 1 && a::one_term_potential(*s) <= 2));
    assert_eq!(a::one_term_pair_count(), states.len() * states.len());
}

#[test]
fn twentyfourth_reading_and_series_are_computed() {
    let both = |x: u32| x == 0 || x == 1;
    let one = |x: u32| x == 0;
    let bystander = |x: u32| x == 2;
    let merged = a::glue_name(2, 0, 1, 0);
    assert!(a::id_either(2, 0, 1, merged, both));
    assert!(a::id_both(2, 0, 1, merged, both));
    assert!(!a::id_never(2, 0, 1, merged, both));
    assert!(a::id_either(2, 0, 1, merged, one));
    assert!(!a::id_both(2, 0, 1, merged, one));
    assert!(a::id_never(3, 0, 1, a::glue_name(3, 0, 1, 2), bystander));
    assert!(!a::id_never(3, 0, 1, a::glue_name(3, 0, 1, 0), bystander));

    let loop_a = [(true, 0u32, 0u32)];
    let arb_a = [(true, 0u32, 1u32)];
    assert_eq!(a::record_of(2, &loop_a), a::record_of(2, &arb_a));
    assert_eq!(a::excess_at(&loop_a, 0, 0), 1);
    assert_eq!(a::excess_at(&arb_a, 0, 0), 0);
    assert_ne!(a::excess_at(&loop_a, 0, 0), a::excess_at(&arb_a, 0, 0));

    for t in 0..=5 {
        assert_eq!(a::two_term_orbits(t as i64) as i128, a::supported_two_term(t), "series {t}");
    }
    let dropped = (a::ways(4, 4) - a::ways(2, 2)) / 2;
    assert_ne!(a::supported_two_term(4), dropped);
    assert_eq!(a::supported_two_term(5), a::two_term_orbits(5) as i128);
}
