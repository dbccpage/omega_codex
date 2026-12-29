//! Tests for the pointing-floor check (former tests/test_check_pointing_floor.py).
//! FINITE_COMPUTATION on carriers of size at most 3. Each "refused" test replaces one
//! operation of the check by a wrong one and expects the check to fail.

use checks_g07::check_pointing_floor as m;
use m::{End, Ops, Rel};
use std::collections::BTreeSet;

#[test]
fn run_passes() {
    let res = m::run_checks();
    assert!(res.ok, "{:?}", res.mismatches);
    assert_eq!(m::LABEL, "FINITE_COMPUTATION");
    assert_eq!(res.counts.len(), m::EXPECTED.len());
    assert_eq!(res.checks.len(), 18);
}

#[test]
fn counts() {
    let res = m::run_checks();
    assert_eq!((res.count("pointed_pairs"), res.count("quivers"), res.count("partner_maps")), (14, 112, 32));
    assert_eq!((res.count("one_way_pointed_relations_on_two"), res.count("of_which_without_loop")), (4, 1));
    assert_eq!(
        (res.count("morphisms_first_to_second_pointing"), res.count("morphisms_second_to_first_pointing"), res.count("morphisms_first_pointing_to_itself")),
        (0, 0, 1)
    );
    assert_eq!((res.count("free_involutions_on_three"), res.count("free_maps_on_three")), (0, 8));
}

#[test]
fn rendered_output_ends_with_pass() {
    let res = m::run_checks();
    let out = m::render(&res);
    assert!(out.trim_end().ends_with("PASS"));
    assert!(out.starts_with("{\"deck_half_relation_is_symmetric_closure\": true, "));
}

#[test]
fn symmetric_edge_is_refused() {
    // the pair together with its reverse is no longer least and no longer one-way
    struct P;
    impl Ops for P {
        fn edge(&self, a: usize, b: usize) -> Rel<usize> {
            BTreeSet::from([(a, b), (b, a)])
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn loop_detector_that_sees_nothing_is_refused() {
    struct P;
    impl Ops for P {
        fn has_loop<V: Ord>(&self, _rel: &Rel<V>) -> bool {
            false
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn morphisms_that_ignore_the_relation_are_refused() {
    // every map counts as a morphism: the self-morphism count is no longer 1
    struct P;
    impl Ops for P {
        fn preserves(&self, _f: &[usize], _a: &Rel<usize>, _b: &Rel<usize>) -> bool {
            true
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn gluing_that_forgets_the_end_bit_is_refused() {
    struct P;
    impl Ops for P {
        fn glue(&self, s: &[usize], _t: &[usize], end: End) -> usize {
            s[end.0]
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn deck_that_fixes_every_end_is_refused() {
    struct P;
    impl Ops for P {
        fn deck(&self, end: End) -> End {
            end
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn shared_ends_are_refused() {
    // both ends of a token are the same end: the unshared-ends relation gains a loop
    struct P;
    impl Ops for P {
        fn end_t(&self, o: usize) -> End {
            (o, false)
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn symmetry_test_that_accepts_everything_is_refused() {
    struct P;
    impl Ops for P {
        fn is_symmetric<V: Ord + Clone>(&self, _rel: &Rel<V>) -> bool {
            true
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn direction_counts() {
    assert_eq!(m::run_checks().count("quivers_differing_from_reverse"), 84);
}

#[test]
fn relation_that_forgets_the_direction_is_refused() {
    // a quiver relation closed under converse: forward and reverse no longer differ
    struct P;
    impl Ops for P {
        fn q_rel(&self, s: &[usize], t: &[usize]) -> Rel<usize> {
            (0..s.len()).flat_map(|o| [(s[o], t[o]), (t[o], s[o])]).collect()
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn half_relation_that_keeps_the_direction_is_refused() {
    struct P;
    impl Ops for P {
        fn deck_half_rel(&self, s: &[usize], t: &[usize]) -> Rel<usize> {
            m::Standard.q_rel(s, t)
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}

#[test]
fn smaller_carrier_bound_changes_the_counts() {
    struct P;
    impl Ops for P {
        fn carrier_sizes(&self) -> Vec<usize> {
            vec![1, 2]
        }
    }
    assert!(!m::run_checks_with(&P).ok);
}
