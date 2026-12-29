//! Tests for the minimum hitting-set retraction check (former
//! tests/test_check_minimum_hitting_set_retraction.py). FINITE_COMPUTATION on the declared
//! bound. The census is computed once; expectation mutations are compared against it.

use checks_g07::check_minimum_hitting_set_retraction as m;
use checks_g07::pyjson::{Style, J};
use num_bigint::BigInt;
use std::sync::OnceLock;

fn census() -> &'static m::Census {
    static C: OnceLock<m::Census> = OnceLock::new();
    C.get_or_init(m::census)
}

fn result() -> J {
    m::check_census(census(), &m::expected())
}

fn sets(v: &[&[u8]]) -> Vec<m::Set> {
    v.iter().map(|s| s.to_vec()).collect()
}

/// Add one to the integer at `path` of a JSON object.
fn bump(j: &mut J, path: &[&str]) {
    let J::Obj(items) = j else { panic!("not an object") };
    let slot = &mut items.iter_mut().find(|(k, _)| k == path[0]).expect("key").1;
    if path.len() > 1 {
        return bump(slot, &path[1..]);
    }
    let J::Int(n) = slot else { panic!("not an integer") };
    *n += BigInt::from(1);
}

fn mismatch_names(r: &J) -> Vec<String> {
    let Some(J::Arr(list)) = r.get("mismatches") else { panic!("no mismatches list") };
    list.iter().map(|x| match x.get("count") { Some(J::Str(s)) => s.clone(), _ => panic!("no count") }).collect()
}

#[test]
fn control() {
    assert!(m::control());
    assert_eq!(result().get("control_ok"), Some(&J::Bool(true)));
}

#[test]
fn negative_cases_each_refused() {
    let neg = m::negative_cases();
    assert_eq!(neg.len(), 4);
    for (name, refused) in neg {
        assert!(refused, "{name}");
    }
}

#[test]
fn non_hitting_refused_directly() {
    assert!(!m::verify_retraction(&[0], &[], &sets(&[&[0, 1], &[2, 3]])).is_empty());
}

#[test]
fn non_minimum_named_instance() {
    let conf = sets(&[&[0, 1], &[2, 3]]);
    assert!(m::verify_retraction(&[0, 1, 2, 3], &[], &conf).is_empty());
    assert_eq!(m::verify_minimum(&[0, 1, 2, 3], &[], &conf), ["not of minimum cardinality"]);
    assert!(m::verify_minimum(&[0, 2], &[], &conf).is_empty());
}

#[test]
fn axiom_retraction_refused() {
    let conf = sets(&[&[0, 1]]);
    assert!(!m::verify_retraction(&[1], &[1], &conf).is_empty());
    assert_eq!(m::property_checks(&[1], &conf, &[1]), ["axiom_retracted"]);
    assert!(m::property_checks(&[], &conf, &[1]).is_empty());
}

#[test]
fn weight_stage() {
    assert_eq!(m::weight_stage(&sets(&[&[0, 3], &[1, 2], &[2, 3]])), sets(&[&[0, 3], &[1, 2]]));
    assert!(m::weight_stage(&[]).is_empty());
}

#[test]
fn all_axiom_conflict_refused() {
    assert!(m::method_a(&[1, 2], &sets(&[&[1, 2]])).0.is_none());
    assert!(m::method_b(&[1, 2], &sets(&[&[1, 2]])).is_none());
}

#[test]
fn counts_match_expected() {
    let r = result();
    assert_eq!(r.get("ok"), Some(&J::Bool(true)), "{:?}", r.get("mismatches"));
    let J::Obj(expected) = m::expected() else { panic!() };
    assert_eq!(expected.len(), 11);
    for (k, v) in expected {
        assert_eq!(r.get(&k).map(|x| x.dumps(Style::SORTED)), Some(v.dumps(Style::SORTED)), "{k}");
    }
    assert_eq!(census().families, 4992);
    assert_eq!(census().instances, 159744);
}

#[test]
fn no_disagreement_and_no_property_failure() {
    assert_eq!(census().method_disagreements, 0);
    assert_eq!(census().property_failures.len(), 3);
    assert!(census().property_failures.values().all(|v| *v == 0));
}

#[test]
fn tie_break_order() {
    let (a, _) = m::method_a(&[], &sets(&[&[0, 1], &[0, 2], &[1, 2]]));
    assert_eq!(a.unwrap()[0], vec![0, 1]);
}

#[test]
fn printed_result_is_a_pass_with_the_label() {
    // main() prints this object and PASS; the census is not recomputed here.
    let r = result();
    assert!(r.dumps(Style::SORTED).contains("FINITE_COMPUTATION"));
    assert_eq!(r.get("ok"), Some(&J::Bool(true)));
}

#[test]
fn mutation_scalar_counts() {
    for key in ["non_unique_minimum", "non_unique_after_weight", "property_checks", "refused_all_axiom_conflict"] {
        let mut exp = m::expected();
        bump(&mut exp, &[key]);
        let r = m::check_census(census(), &exp);
        assert_eq!(r.get("ok"), Some(&J::Bool(false)));
        assert!(mismatch_names(&r).contains(&key.to_string()), "{key}");
    }
}

#[test]
fn mutation_distribution() {
    let mut exp = m::expected();
    bump(&mut exp, &["min_size_distribution", "2"]);
    let r = m::check_census(census(), &exp);
    assert_eq!(r.get("ok"), Some(&J::Bool(false)));
    assert!(mismatch_names(&r).contains(&"min_size_distribution".to_string()));
}
