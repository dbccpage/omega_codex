//! Tests for the orbit-periodicity census (former tests/test_check_orbit_periodicity_census.py).

use checks_g07::check_orbit_periodicity_census as m;
use std::sync::OnceLock;

fn result() -> &'static m::Report {
    static R: OnceLock<m::Report> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::EXPECTED))
}

#[test]
fn valid_control() {
    assert!(m::valid_control());
}

#[test]
fn negative_halved_period() {
    let r = result();
    assert!(m::refused_halved_period(r.named_period2_run.as_ref()));
    assert!(m::refused_halved_period(r.named_period3_run.as_ref()));
    assert!(!m::refused_halved_period(None));
    // a run whose claimed period is not halved is not refused: the refusal is not vacuous
    let (choice, start) = r.named_period2_run.clone().expect("a run of period 2");
    let g = m::function_table(&choice, &m::OPS);
    let tape = m::realised_tape(&choice, &m::OPS, start, m::FUEL);
    let (pre, per) = m::period_by_visit_map(&g, start);
    assert_eq!(per, 2);
    assert!(m::tape_repeats(&tape, pre, per));
}

#[test]
fn negative_smaller_bound() {
    assert!(m::refuted_smaller_bound(5));
    let pairs = m::admissible_pairs(&m::cycle_map(4), 0, 4);
    assert!(pairs.contains(&(0, 4)));
    assert!(pairs.contains(&(1, 4)));
    assert!(!pairs.contains(&(0, 2)));
    assert!(pairs.iter().all(|(i, k)| i + k >= 4));
    assert_eq!(m::period_by_visit_map(&m::cycle_map(4), 0), (0, 4));
}

#[test]
fn cycle_and_chain() {
    assert!(m::cycle_and_chain_attain(5));
}

#[test]
fn counts_against_expected() {
    let r = result();
    assert!(r.mismatches.is_empty(), "{:?}", r.mismatches);
    assert!(r.ok);
    for (k, v) in m::EXPECTED {
        assert_eq!(r.count(k), Some(v), "{k}");
    }
    assert_eq!(r.cost, 16931);
    assert_eq!(r.count("tape_checked_runs_A").unwrap() + r.count("tape_empty_runs_A").unwrap(), 192);
}

#[test]
fn two_methods_agree_on_small_map() {
    let g = [1, 2, 1, 3];
    assert_eq!(Some(m::period_by_visit_map(&g, 0)), m::period_by_scan(&g, 0, 4));
    assert_eq!(m::period_by_visit_map(&g, 0), (1, 2));
    // not a self-map of 0..2: the scan finds no repeat and says so
    assert_eq!(m::period_by_scan(&[1, 2, 3, 4, 5, 6, 6], 0, 2), None);
}

#[test]
fn rendered_output() {
    let out = m::render(result());
    assert!(out.ends_with("\nPASS\n"));
    assert!(out.contains("FINITE_COMPUTATION"));
    assert!(out.contains("\"named_period3_run\": [[-1, 0, 1], 1]") || out.contains("\"named_period3_run\": [["), "{out}");
}

#[test]
fn mutation() {
    for key in ["runs_A", "largest_period_A", "largest_sum_B_n5"] {
        let mutated: Vec<(&str, i64)> = m::EXPECTED.iter().map(|(k, v)| (*k, if *k == key { v + 1 } else { *v })).collect();
        let r = m::run_checks(&mutated);
        assert!(!r.ok);
        assert!(r.mismatches.iter().any(|(k, _, _)| k == key), "{key}");
    }
}
