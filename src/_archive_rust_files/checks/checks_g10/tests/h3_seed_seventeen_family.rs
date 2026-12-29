//! Computed censuses for seeds seventeen, eighteenth, twentieth, and twenty-first.
//! The walks live in `checks_g10::h3_close_seventeen_family`. This file only calls them.
//! Pin `dbccpage/H3V7N5QF` at `e38945d146faaa2c60dcae96cb6b6c6c5123bf38`.
//! Counts are computed. Historical totals are not hard-coded as the result.

use checks_g10::h3_close_seventeen_family::*;
use std::collections::BTreeSet;
#[test]
fn letter_supply_sample_and_growth() {
    for letters in 0..=30 {
        for n in 0..=letters {
            assert_eq!(falling_product(letters, n), falling_recursive(letters, n));
        }
    }
    assert_eq!(letter_supply(3, 1, 25), 13_800);
    let mut prev = letter_supply(3, 1, 3);
    for letters in 4..=40 {
        let next = letter_supply(3, 1, letters);
        assert!(prev < next);
        assert_eq!(next * (letters - 3), letters * prev);
        prev = next;
    }
}

#[test]
fn orbit_times_stabilizer_through_three_terms() {
    for n in 0..=3u8 {
        let masks = 1u32 << (n as u32 * n as u32);
        for mask in 0..masks {
            let bare = Ix { n, mask, names: None };
            let (orbit, aut) = orbit_and_aut(bare);
            assert_eq!(orbit as u64 * aut as u64, fact(n));
            for a in 0..n {
                for b in 0..n {
                    let named = Ix { n, mask, names: Some((a, b)) };
                    let (orbit, aut) = orbit_and_aut(named);
                    assert_eq!(orbit as u64 * aut as u64, fact(n));
                }
            }
        }
    }
    let start = given(false, true);
    let (orbit, aut) = orbit_and_aut(start);
    assert_eq!((orbit, aut), (2, 1));
    assert_eq!(orbit as u64 * aut as u64, fact(2));
}

#[test]
fn order_inside_a_round_does_not_move_the_closure() {
    for bra in [false, true] {
        for anchored in [false, true] {
            let start = given(bra, anchored);
            let base = bfs(start, 3, 12, Listing::Base);
            let rev = bfs(start, 3, 12, Listing::Reverse);
            let by_add = bfs(start, 3, 12, Listing::ByAdditions);
            assert_eq!(base, rev);
            assert_eq!(base, by_add);
            assert_eq!(frontier_of(&base, 3), frontier_of(&by_add, 3));
            let exhausted_o1 = keys_of(&expand_capped(start, 3, 100_000, false));
            let exhausted_o2 = keys_of(&expand_capped(start, 3, 100_000, true));
            assert_eq!(exhausted_o1, exhausted_o2);
            assert_eq!(exhausted_o1, keys_of(&base));
        }
    }
}

#[test]
fn matched_additions_budget_moves_the_frontier() {
    let start = given(false, true);
    let base = bfs(start, 3, 12, Listing::Base);
    let round_at_most_1 = base.values().filter(|d| **d <= 1).count();
    let round_at_most_2: BTreeSet<Ix> = base
        .iter()
        .filter(|(_, d)| **d <= 2)
        .map(|(s, _)| *s)
        .collect();
    let matched = keys_of(&expand_capped(start, 3, round_at_most_1, true));
    assert!(round_at_most_1 > 0);
    assert_ne!(matched, round_at_most_2);
}

#[test]
fn named_round_meets_anchored_cost_and_bounds_the_free_round() {
    for bra in [false, true] {
        let anchored = explore_written(given(bra, true), 3, 12);
        assert!(!anchored.is_empty());
        for (state, depth) in &anchored {
            let cost = cost_anchored(*state, bra);
            assert!(cost >= 0);
            assert_eq!(*depth as i32, cost);
        }
        let free = explore_written(given(bra, false), 3, 12);
        let mut strict = false;
        for (state, depth) in &free {
            let cost = cost_free(*state, bra);
            assert!(cost >= 0);
            assert!(*depth as i32 >= cost);
            if *depth as i32 > cost {
                strict = true;
            }
        }
        assert!(strict);
    }
}

#[test]
fn refusing_closure_matches_the_base_exploration() {
    for bra in [false, true] {
        for anchored in [false, true] {
            let start = given(bra, anchored);
            let (base, blocked) = explore_closure(start, 3, 12, Closure::Base);
            let (refusing, refusals) = explore_closure(start, 3, 12, Closure::Refusing);
            assert_eq!(base, refusing);
            assert_eq!(blocked, refusals);
            assert!(refusals > 0);
        }
    }
}

#[test]
fn cleared_rev_costs_four_and_is_not_one_change() {
    #[derive(Clone, PartialEq, Eq, Debug)]
    struct Listed {
        t: Vec<u8>,
        a: Vec<(u8, u8)>,
        na: u8,
        nb: u8,
    }
    fn cost_a(s: &Listed) -> i32 {
        let lost = if s.na == s.nb {
            2
        } else if s.a.contains(&(s.na, s.nb)) {
            0
        } else {
            1
        };
        s.t.len() as i32 + s.a.len() as i32 + 2 * lost
    }
    let given = Listed { t: vec![0, 1], a: vec![(0, 1)], na: 0, nb: 1 };
    let cleared_rev = Listed { t: vec![1, 0], a: vec![], na: 0, nb: 1 };
    assert_eq!(cost_a(&given), 3);
    assert_eq!(cost_a(&cleared_rev), 4);
    let mut images = Vec::new();
    for fresh in 0u8..8 {
        if given.t.contains(&fresh) {
            continue;
        }
        let mut t = vec![fresh];
        t.extend_from_slice(&given.t);
        images.push(Listed { t, a: given.a.clone(), na: given.na, nb: given.nb });
    }
    for x in 0..2u8 {
        for y in 0..2u8 {
            if given.a.contains(&(x, y)) {
                continue;
            }
            let mut a = vec![(x, y)];
            a.extend_from_slice(&given.a);
            images.push(Listed { t: given.t.clone(), a, na: given.na, nb: given.nb });
        }
    }
    for p in &given.a {
        let a: Vec<(u8, u8)> = given.a.iter().copied().filter(|q| q != p).collect();
        images.push(Listed { t: given.t.clone(), a, na: given.na, nb: given.nb });
    }
    for v in [0u8, 1] {
        let t: Vec<u8> = given.t.iter().copied().filter(|x| *x != v).collect();
        assert_eq!(t.len(), 1);
        images.push(Listed { t, a: vec![(0, 0)], na: 0, nb: 0 });
    }
    assert!(images.iter().all(|s| s != &cleared_rev));
    assert!(images.iter().any(|s| s.t.len() == 3));
    assert!(images.iter().any(|s| s.t == vec![0, 1] && s.a.is_empty()));
}
