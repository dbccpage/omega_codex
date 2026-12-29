#![cfg(feature = "grp_b")]
//! Tests for `check_no_cloning_storage` (no-cloning obstruction values and the 3/4 bound
//! for classical storage of a qubit). FINITE_COMPUTATION over Q(i).
//!
//! Ported from tests/test_no_cloning_storage.py. Dropped: `test_mutated_gap_is_caught`,
//! which asserted x != x + 1/8 and so checked nothing about the certificate. In its place
//! `nonpositive_effects_are_refused_though_they_would_score_one` shows the admission check
//! is what keeps S <= 3/4. The redundant `assertNotEqual(len(ok), 13)` after `== 10` is
//! replaced by the breakdown of the ten subsets.

use checks_g05::drop_one_imports::gauss::*;
use checks_g05::no_cloning_storage as ncs;
use std::process::Command;

#[test]
fn every_case_ok_and_counts() {
    let res = ncs::run_cases();
    for r in &res {
        assert!(r.ok, "{}: {}", r.case, r.detail);
    }
    assert_eq!(res.iter().filter(|r| r.kind == "valid").count(), 20);
    assert_eq!(res.iter().filter(|r| r.kind == "refusal").count(), 11);
}

#[test]
fn obstruction_values() {
    let plus = ncs::vecg(&[(1, 0), (1, 0)]);
    assert_eq!(ncs::obstruction(&ncs::vecg(&[(1, 0), (0, 0)]), &plus).unwrap(), qr(1, 4));
    assert_eq!(ncs::obstruction(&plus, &ncs::vecg(&[(0, 1), (0, 1)])).unwrap(), qi(0));
    assert_eq!(ncs::cloning_fidelity(2, 1, 2).unwrap(), qr(5, 6));
}

#[test]
fn census_is_ten() {
    // the legacy record's note says 13 subsets; the count computed here is 10:
    // the empty set, six singletons and the three orthogonal pairs
    let ok = ncs::six_state_census().unwrap();
    assert_eq!(ok.len(), 10);
    assert_eq!(ok.iter().filter(|s| s.is_empty()).count(), 1);
    assert_eq!(ok.iter().filter(|s| s.len() == 1).count(), 6);
    assert_eq!(ok.iter().filter(|s| s.len() == 2).count(), 3);
}

#[test]
fn bound_holds_and_is_attained() {
    let z = [ncs::density(&ncs::six("z+")).unwrap(), ncs::density(&ncs::six("z-")).unwrap()];
    let c = ncs::storage_certificate(&z, &z).unwrap();
    assert_eq!(c.average, qr(3, 4));
    assert_eq!(c.gap, c.slacks.iter().fold(qi(0), |t, x| t + x) / qi(8));
    assert_eq!(ncs::sweep().unwrap(), qr(3, 4));
}

#[test]
fn nonpositive_effects_are_refused_though_they_would_score_one() {
    let e = [ncs::herm(qi(1), qi(0), g(1, 0)), ncs::herm(qi(0), qi(1), g(-1, 0))];
    let p = [ncs::density(&ncs::six("x+")).unwrap(), ncs::density(&ncs::six("x-")).unwrap()];
    assert_eq!(ncs::raw_average(&e, &p).unwrap(), qi(1));
    assert_eq!(ncs::storage_certificate(&e, &p), Err(Fail::Refusal("an effect is not positive semidefinite".into())));
}

#[test]
fn refusals() {
    let (zp, zm) = (ncs::herm(qi(1), qi(0), G::zero()), ncs::herm(qi(0), qi(1), G::zero()));
    assert!(matches!(ncs::storage_certificate(&[ident(2), ident(2)], &[zp, zm]), Err(Fail::Refusal(_))));
    assert!(matches!(ncs::cloning_fidelity(2, 3, 2), Err(Fail::Refusal(_))));
    assert!(matches!(ncs::inner(&[g(1, 0)], &[g(1, 0), g(0, 0)]), Err(Fail::Refusal(_))));
}

#[test]
fn cli_json_and_text() {
    let bin = env!("CARGO_BIN_EXE_check_no_cloning_storage");
    let out = Command::new(bin).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    let rows = data.as_array().unwrap();
    assert_eq!(rows.len(), 31);
    assert!(rows.iter().all(|r| r["ok"] == true));
    let text = String::from_utf8(Command::new(bin).output().unwrap().stdout).unwrap();
    assert!(text.contains("OK   valid    obstruction_zero_plus: accepted"), "{text}");
    assert!(text.contains("OK   refusal  refuse_irrational_axis: refused: axis is not a unit vector"), "{text}");
}
