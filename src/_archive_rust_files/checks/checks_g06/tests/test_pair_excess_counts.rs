//! Tests for the seed 22/23/25 orbit and deciding-set check.
//!
//! FINITE_COMPUTATION at reduced bounds.

use checks_g06::jobj;
use checks_g06::pair_excess_counts as pec;
use checks_g06::pyjson::J;
use num_traits::Zero;
use std::process::Command;
use std::time::Instant;

const REDUCED: [&str; 8] = ["--max-t", "5", "--max-t3", "3", "--max-t23", "4", "--layer-rounds", "5"];

fn ints(items: &[i128]) -> J {
    J::from(items.to_vec())
}

#[test]
fn binary_exits_zero_and_prints_bounds() {
    let start = Instant::now();
    let out = Command::new(env!("CARGO_BIN_EXE_check_pair_excess_counts")).args(REDUCED).output().unwrap();
    assert!(start.elapsed().as_secs_f64() < 10.0);
    let stdout = String::from_utf8(out.stdout).unwrap();
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    assert!(stdout.contains("FINITE_COMPUTATION: bounds"));
    assert!(stdout.contains("\"rounds_summed\": 100"));
    assert!(stdout.trim_end().ends_with("PASS"));
}

#[test]
fn summary_figures() {
    let bounds = pec::Bounds { max_t: 5, max_t3: 3, census_terms: 5, layer_rounds: 5, max_t23: 4, ..Default::default() };
    let s = pec::run_all_checks(bounds).unwrap();
    assert_eq!(s["failures"], J::Arr(vec![]));
    assert_eq!(s["checked"], J::Bool(true));
    assert_eq!(s["label"], J::from("FINITE_COMPUTATION"));
    assert_eq!(s["seed22"]["sum_rounds"], J::Int(31_391_855));
    assert_eq!(s["seed23"]["sum_rounds"], J::Int(642_248));
    assert_eq!(s["seed22"]["two_term"], ints(&[1, 4, 18, 44, 100, 180]));
    assert_eq!(s["seed23"]["two_term"], ints(&[1, 4, 11, 22, 37]));
    let c5 = &s["seed25_census"]["5"];
    assert_eq!(c5["triple_sets_up_to_writing"], J::Int(34));
    assert_eq!(c5["orbits_by_size"]["6"], jobj! { "sets" => 6, "deciding" => 3 });
    assert_eq!(c5["labelled_by_size"]["6"], jobj! { "sets" => 210, "deciding" => 125 });
    assert!(s["not_claimed"].as_str().unwrap().contains("no general rank criterion"));
}

#[test]
fn two_zero_convention() {
    assert_eq!(pec::two22(0), 1);
    assert_eq!(pec::brute22(2, 0), 1);
    assert_eq!(pec::two22_closed_form_only(0), 0);
    assert_eq!(pec::round_count(2, &pec::two22), 3);
    assert_eq!(pec::round_count(2, &pec::two22_closed_form_only), 2);
    // dropping the convention changes the 100-round total by exactly one
    let total_without: i128 = (0..101).map(|r| pec::round_count(r, &pec::two22_closed_form_only)).sum();
    assert_eq!(total_without, 31_391_854);
}

#[test]
fn burnside_matches_listing_small() {
    for (n, tmax) in [(1usize, 4i64), (2, 4), (3, 2)] {
        let listed: Vec<i128> = (0..=tmax).map(|t| pec::brute22(n, t)).collect();
        assert_eq!(pec::burnside22(n, tmax).unwrap(), listed);
    }
}

#[test]
fn wrong_closed_forms_are_detected() {
    // a perturbed seed-23 formula disagrees with the listing
    let wrong: Vec<i128> = (0..5).map(|t| 2 * t * t + t).collect();
    let listed: Vec<i128> = (0..5).map(|t| pec::brute23(2, t)).collect();
    assert_ne!(wrong, listed);
    // the seed-22 formula is not the seed-23 count
    let a: Vec<i128> = (1..4).map(pec::two22).collect();
    let b: Vec<i128> = (1..4).map(pec::two23).collect();
    assert_ne!(a, b);
}

#[test]
fn two_triples_through_an_edge_do_not_decide_at_four_terms() {
    let all_rows: Vec<Vec<i64>> =
        [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)].iter().map(|&t| pec::around(4, t)).collect();
    let (dec, wit) = pec::decide_set(4, &[(0, 1, 2), (0, 1, 3)], &all_rows).unwrap();
    assert!(!dec);
    let wit = wit.unwrap();
    assert!(pec::dot(&pec::around(4, (0, 1, 2)), &wit).is_zero());
    assert!(pec::dot(&pec::around(4, (0, 1, 3)), &wit).is_zero());
    assert!(all_rows.iter().any(|r| !pec::dot(r, &wit).is_zero()));
    let (dec3, wit3) = pec::decide_set(4, &[(0, 1, 2), (0, 1, 3), (0, 2, 3)], &all_rows).unwrap();
    assert!(dec3);
    assert!(wit3.is_none());
}

#[test]
fn a_failed_comparison_is_reported_and_exits_one() {
    let mut out = Vec::new();
    let args: Vec<String> = ["--max-t", "2", "--max-t3", "1", "--max-t23", "1", "--layer-rounds", "2",
                             "--census-terms", "3", "--rounds", "5"].iter().map(|s| s.to_string()).collect();
    let code = pec::main_with(&args, &mut out);
    let text = String::from_utf8(out).unwrap();
    // with 5 rounds the ten-entry round prefix cannot be reproduced
    assert_eq!(code, 1);
    assert!(text.trim_end().ends_with("FAIL: seed22 round prefix; seed23 round prefix"), "{text}");
}

#[test]
fn flags_parse_as_in_the_source() {
    let to = |a: &[&str]| a.iter().map(|s| s.to_string()).collect::<Vec<_>>();
    let d = pec::Bounds::default();
    assert_eq!((d.max_t, d.max_t3, d.max_t23, d.rounds, d.census_terms, d.layer_rounds), (10, 5, 8, 100, 5, 7));
    assert_eq!(pec::parse_args(&to(&["--max-t=3", "--max-t23", "2"])), pec::Parsed::Run(pec::Bounds { max_t: 3, max_t23: 2, ..d }));
    assert_eq!(pec::parse_args(&to(&["--cen", "4"])), pec::Parsed::Run(pec::Bounds { census_terms: 4, ..d }));
    assert!(matches!(pec::parse_args(&to(&["--m", "4"])), pec::Parsed::Error(_)));
    assert!(matches!(pec::parse_args(&to(&["--rounds", "x"])), pec::Parsed::Error(_)));
    assert!(matches!(pec::parse_args(&to(&["--rounds"])), pec::Parsed::Error(_)));
    assert!(matches!(pec::parse_args(&to(&["extra"])), pec::Parsed::Error(_)));
    assert_eq!(pec::parse_args(&to(&["-h"])), pec::Parsed::Help);
}
