#![cfg(feature = "grp_c")]
//! Tests for `check_sharp_observer_census` (sharp-observer census, knowledge census and
//! window-distinct colouring constructor). FINITE_COMPUTATION at the stated bounds only.
//! Ported from tests/test_check_sharp_observer_census.py; every test is kept.

use checks_g05::sharp_observer_census as cso;
use std::collections::BTreeMap;
use std::sync::OnceLock;

type Computed = (cso::Counts, BTreeMap<String, cso::CapacityRow>, BTreeMap<String, cso::ForcedRow>);

fn computed() -> &'static Computed {
    static C: OnceLock<Computed> = OnceLock::new();
    C.get_or_init(cso::compute)
}

fn counts() -> &'static cso::Counts {
    &computed().0
}

// ---------------------------------------------------------------- controls

#[test]
fn controls() {
    for (name, ok) in cso::control_two_points() {
        assert!(ok, "{name}");
    }
}

#[test]
fn hand_values() {
    assert_eq!(counts()["absolute_D4_m2_absolute"], 24); // 4! bijections onto 2-bit codes
    assert_eq!(counts()["absolute_D4_m2_cases"], 256);
    assert_eq!(cso::build_colouring(3, 0), [0, 0, 1, 2]);
}

#[test]
fn capacity_lengths_and_thresholds() {
    let cap = &computed().1;
    assert_eq!(cap.len(), 12);
    for (key, row) in cap {
        assert!(row.ok, "{key}");
        assert_eq!(row.length + 1, row.threshold, "{key}");
        assert!(row.cycle_windows_distinct, "{key}");
    }
    assert_eq!(cap["2,2"].length, 37);
    assert_eq!(cap["4,2"].length, 1029);
}

// ---------------------------------------------------------------- negative cases

#[test]
fn repeated_window_refused() {
    let (refused, repeats) = cso::negative_repeated_window();
    assert!(refused);
    assert_eq!(repeats, 1);
    assert!(!cso::colouring_ok(&[0, 0, 0], 2, 0));
}

#[test]
fn one_past_threshold_refused() {
    for (key, row) in &computed().1 {
        assert!(row.one_past_refused, "{key}");
    }
}

#[test]
fn non_absolute_refused() {
    let (refused, wrong_accepts) = cso::negative_absolute();
    assert!(refused);
    assert!(wrong_accepts); // the wrong criterion disagrees on the named instance
    assert!(!cso::is_absolute(3, &[0b001]));
}

#[test]
fn forced_collision() {
    assert_eq!(computed().2.len(), 7);
    for (key, row) in &computed().2 {
        assert_eq!(row.window_distinct, 0, "{key}");
    }
}

// ---------------------------------------------------------------- counts

#[test]
fn every_count_matches_expected() {
    let exp = cso::expected();
    assert_eq!(counts().keys().collect::<Vec<_>>(), exp.keys().collect::<Vec<_>>());
    for (name, value) in &exp {
        assert_eq!(counts()[name], *value, "{name}");
    }
}

#[test]
fn legacy_numbers() {
    assert_eq!(counts()["sufficiency_D3_m1_sufficient_not_sharp"], 18);
    assert_eq!(counts()["sufficiency_D3_m2_sufficient_not_sharp"], 612);
    assert_eq!(counts()["sufficiency_D4_m2_sufficient_not_sharp"], 11664);
    assert_eq!(counts()["sufficiency_D4_m2_consistent_not_sufficient"], 11664);
    assert_eq!(counts()["partition_D4_m2_sharp_pairs"], 108928);
    assert_eq!(counts()["partition_D4_m2_same_partition_pairs"], 5056);
}

#[test]
fn no_disagreement_counts() {
    for (name, v) in counts() {
        if ["violations", "disagree", "observer_differs", "member_unknown"].iter().any(|s| name.ends_with(s)) {
            assert_eq!(*v, 0, "{name}");
        }
    }
}

// ---------------------------------------------------------------- end to end

#[test]
fn main_report() {
    let (out, code) = cso::report(&cso::run_checks(&cso::expected()));
    assert_eq!(code, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
    let parsed: serde_json::Value = serde_json::from_str(out.lines().next().unwrap()).unwrap();
    assert_eq!(parsed["capacity_lengths"]["4,2"], 1029);
    assert_eq!(parsed["forced_collision"]["2,1"]["colourings"], 4096);
    assert_eq!(parsed["refusals"]["control_passes"], true);
}

#[test]
fn binary_exit_status() {
    let p = std::process::Command::new(env!("CARGO_BIN_EXE_check_sharp_observer_census")).output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    assert!(String::from_utf8(p.stdout).unwrap().trim_end().ends_with("PASS"));
}

// ---------------------------------------------------------------- mutations

#[test]
fn mutations() {
    for name in [
        "sufficiency_D4_m2_sufficient_not_sharp",
        "absolute_D4_m2_absolute",
        "knowledge_D3_all27_known",
        "capacity_windows_total",
    ] {
        let mut mutated = cso::expected();
        *mutated.get_mut(name).unwrap() += 1;
        let res = cso::run_checks(&mutated);
        assert!(!res.ok);
        assert!(res.mismatch_names().contains(&name.to_string()), "{name}");
    }
}
