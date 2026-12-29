//! Tests for the exchange-sign character census. FINITE_COMPUTATION on the declared carriers.
//!
//! Where the Python tests patched a module function or constant, the same replacement is
//! passed here through `Hooks`.
use checks_g08::exchange_sign as m;
use checks_g08::pyjson::J;

fn ok(hooks: &m::Hooks) -> bool {
    m::run_checks(hooks)["ok"] == J::Bool(true)
}

#[test]
fn test_run_passes() {
    let res = m::run_checks(&m::Hooks::standard());
    assert_eq!(res["ok"], J::Bool(true), "{:?}", res["mismatches"]);
    assert_eq!(res["label"].as_str(), Some("FINITE_COMPUTATION"));
}

#[test]
fn test_counts() {
    let res = m::run_checks(&m::Hooks::standard());
    let int = |k: &str| res[k].as_i64().unwrap();
    assert_eq!((int("maps"), int("characters"), int("nontrivial_characters")), (4, 2, 1));
    assert_eq!((int("relative_labels"), int("relative_labels_after_basepoint")), (2, 1));
    assert_eq!(int("free_involutions_on_three"), 0);
}

#[test]
fn test_main_prints_pass() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_exchange_sign_character")).output().unwrap();
    assert_eq!(out.status.code(), Some(0));
    assert!(String::from_utf8_lossy(&out.stdout).trim_end().ends_with("PASS"));
}

#[test]
fn test_trivial_group_law_is_refused() {
    // every product is e: then the sign is no longer multiplicative
    assert!(!ok(&m::Hooks { c2_mul: &|_, _| m::E, ..m::Hooks::standard() }));
}

#[test]
fn test_label_rule_without_negation_is_refused() {
    assert!(!ok(&m::Hooks { is_relative_label: &|lab| lab[0] == lab[1], ..m::Hooks::standard() }));
}

#[test]
fn test_displacement_ignoring_basepoint_is_refused() {
    assert!(!ok(&m::Hooks { displacement: &|_, x| if x { m::R } else { m::E }, ..m::Hooks::standard() }));
}

#[test]
fn test_inverted_displacement_is_refused() {
    assert!(!ok(&m::Hooks { displacement: &|b, x| if b == x { m::R } else { m::E }, ..m::Hooks::standard() }));
}

#[test]
fn test_wrong_polarity_product_is_refused() {
    // (-1)(-1) = -1: the sign stops being a character
    assert!(!ok(&m::Hooks { pol_mul: &|a, b| if a == -1 || b == -1 { -1 } else { 1 }, ..m::Hooks::standard() }));
}

#[test]
fn test_three_polarities_are_refused() {
    assert!(!ok(&m::Hooks { pol: &[1, -1, 0], ..m::Hooks::standard() }));
}
