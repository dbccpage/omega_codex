#![cfg(feature = "grp_b")]
//! Tests for `check_drop_one_imports` (QM-207..211 proxy matrix, import-bundle witnesses,
//! the noisy-Born pairing rival and the integer census of roots of -I). FINITE_COMPUTATION.
//!
//! Ported from tests/test_drop_one_imports.py. Dropped: `j_census(True)` (a bool cannot be
//! passed; an out-of-range bound is tested instead) and the `float_scalar` control.

use checks_g05::drop_one_imports as d1;
use checks_g05::drop_one_imports::gauss::*;
use std::process::Command;

fn set(models: &mut [(String, d1::Model)], name: &str, f: impl FnOnce(&mut d1::Model)) {
    f(&mut models.iter_mut().find(|(n, _)| n == name).unwrap().1);
}

fn row(models: &[(String, d1::Model)], name: &str) -> [bool; 5] {
    d1::admission_matrix(models).into_iter().find(|(n, _)| n == name).unwrap().1
}

#[test]
fn every_case_ok_and_counts() {
    let res = d1::run_cases();
    for r in &res {
        assert!(r.ok, "{}: {}", r.case, r.detail.text());
    }
    assert_eq!(res.iter().filter(|r| r.expect == "accept").count(), 5);
    assert_eq!(res.iter().filter(|r| r.expect == "refuse").count(), 7);
}

#[test]
fn proxy_matrix_is_computed_from_data() {
    let matrix = d1::admission_matrix(&d1::proxy_models());
    assert_eq!(matrix.len(), 5);
    for (k, (name, r)) in matrix.iter().enumerate() {
        for j in 0..5 {
            assert_eq!(r[j], j != k, "{name} {}", d1::PREDICATES[j].0);
        }
    }
    // a mutated model changes the computed entry, so the entries are not stored flags
    let mut models = d1::proxy_models();
    set(&mut models, "M_-209", |m| m.observables = (pauli_x(), pauli_z()));
    assert!(row(&models, "M_-209")[2]);
    assert!(matches!(d1::check_proxy_matrix(&models), Err(Fail::Refusal(_))));
}

#[test]
fn p207_reads_the_matrices() {
    let mut models = d1::proxy_models();
    assert!(d1::p207_phase_fiber(&models[4].1));
    let x4 = models[1].1.observables.0.clone();
    set(&mut models, "M_-211", |m| m.observables = (x4, d1::pauli_z4()));
    assert!(!d1::p207_phase_fiber(&models[4].1));
    assert!(matches!(d1::check_proxy_matrix(&models), Err(Fail::Refusal(_))));
}

#[test]
fn rank_does_not_depend_on_the_pairing() {
    let zero = |_: &GMat, _: &GMat| qi(0);
    assert_eq!(d1::audit(&zero, &d1::bell_state()).unwrap().1, 16);
}

#[test]
fn side_values() {
    let v = d1::proxy_side_values();
    assert_eq!(v.quasi_on_psi_minus, qr(-1, 8));
    assert_eq!(v.quartic_i3_111, qi(36));
    assert_eq!(v.rho_alt_det, qr(-5, 16));
}

#[test]
fn rival_pairing_differs_and_passes() {
    let (channel, joint) = d1::noisy_born().unwrap();
    let pairing = |e: &GMat, rho: &GMat| d1::born_pairing(e, &channel.apply(rho));
    assert_eq!(d1::audit(&pairing, &joint).unwrap(), (vec![], 16));
    assert_eq!(d1::audit(&d1::born_pairing, &d1::bell_state()).unwrap(), (vec![], 16));
    let (e0, rho0) = (d1::complex_effects()[0].clone(), d1::complex_states()[0].clone());
    assert_eq!(d1::born_pairing(&e0, &rho0), qi(1));
    assert_eq!(pairing(&e0, &rho0), qr(5, 9));
}

#[test]
fn gluing_check_sees_only_the_reduced_state() {
    // the joint-table check compares marginals with the local pairing on the declared
    // marginal I/2; every unital channel fixes I/2, so even the noiseless Bell table glues
    // with the noisy local pairing
    let (channel, _joint) = d1::noisy_born().unwrap();
    let pairing = |e: &GMat, rho: &GMat| d1::born_pairing(e, &channel.apply(rho));
    assert!(d1::audit(&pairing, &d1::bell_state()).unwrap().0.is_empty());
    let half = mscale(&gq(qr(1, 2)), &ident(2));
    assert_eq!(channel.apply(&half), half);
}

#[test]
fn nonlinear_rival_fails_named_checks() {
    let sq = |e: &GMat, rho: &GMat| d1::born_pairing(e, rho) * d1::born_pairing(e, rho);
    assert_eq!(d1::audit(&sq, &d1::bell_state()).unwrap().0, vec!["normalization", "transport", "gluing"]);
}

#[test]
fn census() {
    assert_eq!(d1::j_census(2).unwrap().0, 10);
    assert_eq!(d1::j_census(7).unwrap().0, 26);
    assert_eq!(d1::j_census(0).unwrap(), (0, vec![]));
    assert!(matches!(d1::j_census(-1), Err(Fail::Refusal(_))));
    assert!(matches!(d1::j_census(41), Err(Fail::Refusal(_))));
}

#[test]
fn refusals() {
    assert!(matches!(d1::kraus_channel(&[ident(2), pauli_x()]), Err(Fail::Refusal(_))));
    let (states, effects, meas) = (d1::complex_states(), d1::complex_effects(), d1::measurements());
    assert!(matches!(
        d1::audit_packet(&d1::born_pairing, &d1::bell_state(), &states, &[], &meas),
        Err(Fail::Refusal(_))
    ));
    assert!(matches!(
        d1::audit_packet(&d1::born_pairing, &d1::bell_state(), &[imat_g(&[[1, 0], [0, -1]])], &effects, &meas),
        Err(Fail::Refusal(_))
    ));
    assert!(matches!(d1::mat(vec![vec![g(1, 0), g(0, 0)]]), Err(Fail::Refusal(_))));
}

#[test]
fn cli_json_and_text() {
    let bin = env!("CARGO_BIN_EXE_check_drop_one_imports");
    let out = Command::new(bin).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let data: serde_json::Value = serde_json::from_slice(&out.stdout).unwrap();
    assert_eq!(data["ok"], true);
    assert_eq!(data["label"], "FINITE_COMPUTATION");
    assert_eq!(data["cases"][0]["detail"]["off_diagonal_true"], 20);
    assert_eq!(data["cases"][3]["detail"]["witness_values"], serde_json::json!(["1", "5/9"]));
    let text = String::from_utf8(Command::new(bin).output().unwrap().stdout).unwrap();
    assert!(text.contains("ok   j_census: {'bound2': 10, 'bound7': 26, 'commuting': [(0, -1, 1, 0), (0, 1, -1, 0)]}"), "{text}");
    assert!(text.contains("summary: 12/12 cases ok (5 valid accepted, 7 adversarial refused) FINITE_COMPUTATION: PASS"), "{text}");
}
