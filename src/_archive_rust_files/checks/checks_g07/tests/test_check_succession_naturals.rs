//! Tests for the succession-naturals check (DER-500; Lean
//! fm/lean/Math/WitnessedDifference/SuccessionNaturals.lean). Ported from
//! tests/test_check_succession_naturals.py, which tested scripts/check_succession_naturals.py at
//! c4247148381623c7006717dd558b4b81ae74f9e1. A finite check, not a proof: FINITE_COMPUTATION at
//! the stated bounds (carriers of 1..4 elements; the independent walking rule on 1..3 and on
//! the named countermodels). Every mutation of the Python tests is kept: a wrong predicate, a
//! wrong Plus or a wrong fixture must turn the verdict.

use checks_g07::check_succession_naturals as m;
use checks_g07::pyjson::J;
use m::{Hooks, Table, Triple};
use std::collections::{BTreeMap, BTreeSet};
use std::sync::OnceLock;

fn res() -> &'static J {
    static R: OnceLock<J> = OnceLock::new();
    R.get_or_init(m::run)
}

fn int_of(r: &J, name: &str) -> i64 {
    match r.get(name) {
        Some(J::Int(n)) => i64::try_from(n.clone()).unwrap(),
        other => panic!("{name}: {other:?}"),
    }
}

fn int(name: &str) -> i64 {
    int_of(res(), name)
}

fn verdict(r: &J) -> &J {
    r.get("verdict").expect("verdict")
}

fn has_failure(r: &J, name: &str) -> bool {
    r.get("failures").and_then(|f| f.get(name)).is_some()
}

fn negative(r: &J, name: &str) -> J {
    r.get("negative_cases").and_then(|n| n.get(name)).cloned().expect(name)
}

fn by_size(r: &J, name: &str) -> Vec<(String, i64)> {
    let Some(J::Obj(o)) = r.get(name) else { panic!("{name}") };
    o.iter().map(|(k, v)| (k.clone(), if let J::Int(n) = v { i64::try_from(n.clone()).unwrap() } else { panic!() })).collect()
}

/// Independent rule: walk n = 0, 1, 2, ... one step at a time, no table of powers.
fn plus_by_walking_steps(t: &Table, steps: usize) -> BTreeSet<Triple> {
    let mut out = BTreeSet::new();
    let mut b = t.origin;
    let mut image: Vec<Option<usize>> = (0..t.k).map(Some).collect();
    for _ in 0..steps {
        for a in 0..t.k {
            if let Some(c) = image[a] {
                out.insert((a, b, c));
            }
        }
        match t.step[b] {
            None => break,
            Some(nb) => b = nb,
        }
        image = image.iter().map(|x| x.and_then(|x| t.step[x])).collect();
    }
    out
}

fn plus_by_walking(t: &Table) -> BTreeSet<Triple> {
    plus_by_walking_steps(t, 200)
}

#[test]
fn test_verdict() {
    assert_eq!(verdict(res()), &J::from("PASS"));
    assert_eq!(res().get("failures"), Some(&J::Obj(vec![])));
}

#[test]
fn test_counts() {
    let tables: usize = m::SIZES.iter().map(|&k| k * (k + 1).pow(k as u32)).sum();
    let total: usize = m::SIZES.iter().map(|&k| k * k.pow(k as u32)).sum();
    assert_eq!(int("tables"), tables as i64);
    assert_eq!(int("tables"), 2712);
    assert_eq!(int("total_tables"), total as i64);
    assert_eq!(int("total_tables"), 1114);
    assert_eq!(
        by_size(res(), "tables_with_three_clauses_by_size"),
        vec![("1".into(), 1), ("2".into(), 2), ("3".into(), 6), ("4".into(), 24)]
    );
    assert_eq!(int("total_tables_with_three_clauses"), 0);
    assert_eq!(int("least_size_fresh_minimal_not_injective"), 2);
    assert_eq!(by_size(res(), "total_tables_fresh_minimal_not_injective_by_size")[0], ("1".into(), 0));
    assert_eq!(int("nat_window_plus_triples"), (m::NAT_WINDOW * (m::NAT_WINDOW + 1) / 2) as i64);
    assert_eq!(int("histories"), (2i64 << m::HISTORY_LENGTH) - 1);
    assert_eq!(int("count_maps_additive_and_single_to_one"), 1);
    assert!(int("count_maps_additive_only") > 1);
}

/// The numbers the Python script printed at c4247148 (run before the port).
#[test]
fn test_counts_match_the_python_output() {
    assert_eq!(int("work_units"), 2802);
    assert_eq!(int("iterate_uniqueness_cases"), 90);
    assert_eq!(int("operations_with_the_two_laws"), 2434);
    assert_eq!(int("model_pairs"), 617);
    assert_eq!(int("count_maps_additive_only"), 9);
    assert_eq!(int("total_tables_where_plus_is_not_total"), 995);
    assert_eq!(int("total_tables_fresh_minimal_where_right_cancellation_fails"), 86);
    assert_eq!(int("total_tables_injective_minimal_where_a_non_origin_has_an_inverse"), 32);
    assert_eq!(
        by_size(res(), "total_tables_fresh_minimal_not_injective_by_size"),
        vec![("1".into(), 0), ("2".into(), 2), ("3".into(), 12), ("4".into(), 72)]
    );
    assert_eq!(res().get("fixtures").and_then(|f| f.get("cycles_as_stated")), Some(&J::from(6)));
}

#[test]
fn test_negative_cases_refused() {
    let Some(J::Obj(neg)) = res().get("negative_cases") else { panic!("no negative cases") };
    assert_eq!(neg.len(), 9);
    assert!(neg.iter().all(|(_, v)| *v == J::from("REFUSED")), "{neg:?}");
}

#[test]
fn test_plus_against_walking() {
    for k in [1, 2, 3] {
        for t in m::all_tables(k, false) {
            assert_eq!(m::plus_triples(&t), plus_by_walking(&t), "{k} {} {:?}", t.origin, t.step);
        }
    }
    for t in [m::bool_rho(), m::cycle(4), m::loop_swap(), m::two_chain_window(3)] {
        assert_eq!(m::plus_triples(&t), plus_by_walking_steps(&t, 2000));
    }
}

#[test]
fn test_iterate_beyond_the_table_of_powers() {
    let t = m::cycle(2);
    assert_eq!((0..40).map(|n| t.iterate(n)).collect::<Vec<_>>(), (0..40).map(|n| Some(n % 3)).collect::<Vec<_>>());
    let rho = Table::new(4, 0, vec![Some(1), Some(2), Some(3), Some(2)]);
    let mut walked = Vec::new();
    let mut x = 0usize;
    for _ in 0..60 {
        walked.push(Some(x));
        x = rho.step[x].unwrap();
    }
    assert_eq!((0..60).map(|n| rho.iterate(n)).collect::<Vec<_>>(), walked);
}

#[test]
fn test_clauses_on_named_tables() {
    let nat = m::nat_window(5);
    assert!(m::is_injective(&nat) && m::is_fresh(&nat) && m::is_minimal(&nat));
    assert!(m::iter_bijective(&nat));
    assert!(!m::iter_bijective(&m::cycle(3)));
    assert!(!m::is_minimal(&m::two_chain_window(2)));
    assert!(!m::is_coherent(&m::loop_swap()));
    assert!(m::is_coherent(&m::bool_rho()));
}

#[test]
fn test_minimal_against_reached_set() {
    for k in [1, 2, 3] {
        for t in m::all_tables(k, false) {
            assert_eq!(m::is_minimal(&t), m::reached(&t) == (0..k).collect::<BTreeSet<_>>());
        }
    }
}

/// Each two of the clauses hold on some table of at most 3 elements whose iterate map is not
/// a bijection onto the carrier.
#[test]
fn test_only_the_three_clauses_together_give_a_window() {
    let mut seen = BTreeSet::new();
    for k in [1, 2, 3] {
        for t in m::all_tables(k, false) {
            let held = (m::is_injective(&t), m::is_fresh(&t), m::is_minimal(&t));
            if u8::from(held.0) + u8::from(held.1) + u8::from(held.2) == 2 {
                assert!(!m::iter_bijective(&t));
                seen.insert(held);
            }
        }
    }
    assert_eq!(seen.len(), 3);
}

// Mutations: a wrong predicate or a wrong fixture must turn the verdict.

fn run_with(h: Hooks) -> J {
    m::run_with(&h)
}

#[test]
fn test_mutant_minimal_always_true() {
    let r = run_with(Hooks { minimal: |_| true, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "bijective_exactly_under_three_clauses"));
    assert!(has_failure(&r, "minimal_differs_from_reached_set"));
}

#[test]
fn test_mutant_injective_always_true() {
    let r = run_with(Hooks { injective: |_| true, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "bijective_exactly_under_three_clauses"));
    assert_eq!(negative(&r, "boolRho_is_injective"), J::from("NOT REFUSED"));
}

#[test]
fn test_mutant_fresh_always_true() {
    let r = run_with(Hooks { fresh: |_| true, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "only_origin_has_inverse"));
    assert_eq!(negative(&r, "a_cycle_has_a_fresh_origin"), J::from("NOT REFUSED"));
}

/// A weaker reading of (O): only the origin's own step is compared with the origin.
#[test]
fn test_mutant_fresh_as_origin_not_its_own_step() {
    let r = run_with(Hooks { fresh: |t| t.step[t.origin] != Some(t.origin), ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "bijective_exactly_under_three_clauses"));
}

#[test]
fn test_mutant_minimal_as_no_undefined_step() {
    let r = run_with(Hooks { minimal: |t| t.total, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
}

fn plus_one_step_too_many(t: &Table) -> BTreeSet<Triple> {
    plus_by_walking(t).into_iter().filter_map(|(a, b, c)| t.step[c].map(|sc| (a, b, sc))).collect()
}

#[test]
fn test_mutant_plus_counts_one_step_too_many() {
    let r = run_with(Hooks { plus_triples: plus_one_step_too_many, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "right_identity"));
    assert!(has_failure(&r, "nat_window"));
}

#[test]
fn test_mutant_fixture_boolrho_replaced_by_a_swap() {
    let r = run_with(Hooks { bool_rho: || Table::new(2, 0, vec![Some(1), Some(0)]), ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "boolRho"));
}

fn joined(w: usize) -> Table {
    Table::new(2 * w, 0, (0..2 * w).map(|i| (i + 1 < 2 * w).then_some(i + 1)).collect())
}

#[test]
fn test_mutant_two_chain_joined() {
    let r = run_with(Hooks { two_chain_window: joined, ..Hooks::default() });
    assert_eq!(verdict(&r), &J::from("FAIL"));
    assert!(has_failure(&r, "twoChain_window"));
}

#[test]
fn test_count_without_single_to_one_admits_other_maps() {
    let maps: Vec<BTreeMap<Vec<u8>, u32>> = m::count_maps(false);
    assert!(maps.iter().any(|f| f.values().all(|v| *v == 0)));
    assert!(maps.iter().any(|f| f[&vec![b'a']] != f[&vec![b'b']]));
}

#[test]
fn test_forced_law_on_a_cycle() {
    let t = m::cycle(2);
    assert_eq!(m::forced_law_failures(&t, m::plus_triples), (1, 0));
    assert!(m::plus_triples(&t).iter().all(|&(a, b, c)| (a + b) % 3 == c));
}
