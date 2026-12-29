//! Tests for the check_beginning binary. FINITE_COMPUTATION on carriers of size at most 3.
//!
//! Each "refused" test replaces one primitive of the check by a faulty one (an `Ops`
//! implementation overriding one method) and requires the run to fail.

use checks_g06::beginning::{self as m, End, Ops, PointedObject, Rel, Standard};
use checks_g06::pyjson::J;
use std::collections::BTreeMap;

fn ok<O: Ops>(ops: &O) -> bool {
    m::run_checks(ops)["ok"] == J::Bool(true)
}

fn count(res: &J, key: &str) -> i128 {
    res[key].as_i128().unwrap_or_else(|| panic!("no count {key}"))
}

#[test]
fn run_passes() {
    let res = m::run_checks(&Standard);
    assert_eq!(res["ok"], J::Bool(true), "{:?}", res["mismatches"]);
    assert_eq!(res["mismatches"], J::Arr(vec![]));
    assert_eq!(res["label"], J::s("FINITE_COMPUTATION"));
}

#[test]
fn counts() {
    let res = m::run_checks(&Standard);
    assert_eq!((count(&res, "quivers"), count(&res, "supported_quivers")), (112, 54));
    assert_eq!(
        (
            count(&res, "quiver_map_pairs"),
            count(&res, "quiver_map_pairs_with_injective_map"),
            count(&res, "pairs_where_a_loop_is_made"),
            count(&res, "pairs_where_an_injective_map_makes_a_loop"),
        ),
        (3532, 712, 816, 0)
    );
    assert_eq!(
        (
            count(&res, "pointed_relations"),
            count(&res, "targets_where_one_occurrence_has_not_exactly_one_map"),
            count(&res, "targets_where_two_occurrences_have_not_exactly_one_map"),
        ),
        (2337, 0, 2323)
    );
    assert_eq!(
        (count(&res, "maps_from_two_occurrences_into_both_edges"), count(&res, "maps_from_two_occurrences_into_one_edge")),
        (2, 1)
    );
    assert_eq!(
        (count(&res, "models_of_the_bill"), count(&res, "models_with_a_third_place"), count(&res, "models_with_a_second_edge")),
        (196, 192, 188)
    );
    assert_eq!(
        (count(&res, "strictly_raising_pairs"), count(&res, "not_lowering_pairs"), count(&res, "not_lowering_pairs_with_a_loop")),
        (102, 4287, 3771)
    );
}

#[test]
fn main_prints_pass() {
    let mut buf: Vec<u8> = Vec::new();
    let code = m::main_with(&Standard, &mut buf);
    assert_eq!(code, 0);
    assert!(String::from_utf8(buf).unwrap().trim_end().ends_with("PASS"));
}

#[test]
fn a_failing_run_prints_fail_and_returns_one() {
    struct F;
    impl Ops for F {
        fn place_sizes(&self) -> Vec<usize> {
            vec![1, 2]
        }
    }
    let mut buf: Vec<u8> = Vec::new();
    assert_eq!(m::main_with(&F, &mut buf), 1);
    assert!(String::from_utf8(buf).unwrap().trim_end().ends_with("FAIL"));
}

#[test]
fn ends_that_forget_the_target_are_refused() {
    // only sources count as ends: a related place is then no end
    struct F;
    impl Ops for F {
        fn is_end(&self, s: &[usize], _t: &[usize], v: usize) -> bool {
            s.contains(&v)
        }
    }
    assert!(!ok(&F));
}

#[test]
fn gluing_that_forgets_the_end_bit_is_refused() {
    struct F;
    impl Ops for F {
        fn glue<P: Copy>(&self, s: &[P], _t: &[P], end: End) -> P {
            s[end.0]
        }
    }
    assert!(!ok(&F));
}

#[test]
fn classes_that_glue_nothing_are_refused() {
    // every end its own class: two glued ends then reach one place from two classes
    struct F;
    impl Ops for F {
        fn glue_classes(&self, s: &[usize], _t: &[usize]) -> Vec<Vec<End>> {
            m::all_ends(s.len()).into_iter().map(|e| vec![e]).collect()
        }
    }
    assert!(!ok(&F));
}

#[test]
fn support_that_accepts_everything_is_refused() {
    struct F;
    impl Ops for F {
        fn supported(&self, _s: &[usize], _t: &[usize], _n: usize) -> bool {
            true
        }
    }
    assert!(!ok(&F));
}

#[test]
fn every_map_counted_as_injective_is_refused() {
    // a merging map then has to keep the relation, and it does not
    struct F;
    impl Ops for F {
        fn is_injective(&self, _j: &[usize]) -> bool {
            true
        }
    }
    assert!(!ok(&F));
}

#[test]
fn loop_detector_that_sees_nothing_is_refused() {
    struct F;
    impl Ops for F {
        fn has_loop<P: Ord + Copy>(&self, _rel: &Rel<P>) -> bool {
            false
        }
    }
    assert!(!ok(&F));
}

#[test]
fn morphisms_that_ignore_the_relation_are_refused() {
    struct F;
    impl Ops for F {
        fn preserves<P: Ord + Copy, Q: Ord + Copy>(&self, _f: &BTreeMap<P, Q>, _a: &Rel<P>, _b: &Rel<Q>) -> bool {
            true
        }
    }
    assert!(!ok(&F));
}

#[test]
fn shared_ends_are_refused() {
    // both ends of an occurrence are the same end: the object gains a loop
    struct F;
    impl Ops for F {
        fn end_t(&self, o: usize) -> End {
            (o, false)
        }
    }
    assert!(!ok(&F));
}

#[test]
fn reversed_pointing_is_refused() {
    // pointed from the target end to the source end: the asserted pair is not related
    struct F;
    impl Ops for F {
        fn own_ends_object(&self, count: usize) -> PointedObject {
            let (points, rel, a, b) = m::default_own_ends_object(self, count);
            (points, rel, b, a)
        }
    }
    assert!(!ok(&F));
}

#[test]
fn both_ways_test_that_sees_nothing_is_refused() {
    struct F;
    impl Ops for F {
        fn related_both_ways<P: Ord + Copy>(&self, _rel: &Rel<P>) -> bool {
            false
        }
    }
    assert!(!ok(&F));
}

#[test]
fn weak_rise_in_place_of_strict_rise_is_refused() {
    // "does not lower" admits loops, so the one-way conclusion fails
    struct F;
    impl Ops for F {
        fn strictly_raises(&self, rel: &Rel<usize>, mu: &[usize]) -> bool {
            m::default_does_not_lower(rel, mu)
        }
    }
    let res = m::run_checks(&F);
    assert_eq!(res["ok"], J::Bool(false));
    assert_eq!(res["strict_rise_gives_no_loop_and_one_way"], J::Bool(false));
}

#[test]
fn strict_rise_in_place_of_weak_rise_changes_the_counts() {
    struct F;
    impl Ops for F {
        fn does_not_lower(&self, rel: &Rel<usize>, mu: &[usize]) -> bool {
            m::default_strictly_raises(rel, mu)
        }
    }
    assert!(!ok(&F));
}

#[test]
fn smaller_carrier_changes_the_counts() {
    struct F;
    impl Ops for F {
        fn place_sizes(&self) -> Vec<usize> {
            vec![1, 2]
        }
    }
    assert!(!ok(&F));
}

#[test]
fn one_occurrence_only_changes_the_counts() {
    struct F;
    impl Ops for F {
        fn occurrence_counts(&self) -> Vec<usize> {
            vec![1]
        }
    }
    assert!(!ok(&F));
}
