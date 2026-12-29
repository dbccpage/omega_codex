//! Tests for the Gamma reconciliation certificates, residual splitting, the closure premium
//! and the repair-policy refutation (port of tests/test_gamma_reconciliation.py).
//! FINITE_COMPUTATION.
//!
//! Not ported: the bool half of `test_sign_vectors_refuse_bools` (a sign vector is a list
//! of integers here; a non-sign integer is refused instead).

use checks_g04::cli::CaseRow;
use checks_g04::exact::{qi, qr, qv, Q};
use checks_g04::gamma_reconciliation as gr;
use checks_g04::pyjson::parse;
use num_bigint::BigInt;
use std::process::Command;
use std::sync::OnceLock;

fn results() -> &'static Vec<CaseRow> {
    static R: OnceLock<Vec<CaseRow>> = OnceLock::new();
    R.get_or_init(gr::run_cases)
}

fn carrier(spec: &gr::CarrierSpec) -> gr::Carrier {
    gr::carrier(spec.0, &spec.1, &spec.2).unwrap()
}

#[test]
fn every_case_ok() {
    let bad: Vec<_> = results().iter().filter(|r| !r.ok).map(|r| (&r.case, &r.detail)).collect();
    assert!(bad.is_empty(), "{bad:?}");
    assert_eq!(results().iter().filter(|r| r.expect_accept).count(), 20);
    assert_eq!(results().iter().filter(|r| !r.expect_accept).count(), 66);
}

#[test]
fn quotient_values() {
    let p = gr::duplicated(&[1, 1]).unwrap();
    assert_eq!((p.raw(&qv(&[1])).unwrap(), p.quotient(&qv(&[1])).unwrap().value), (qi(2), qi(1)));
    let pw = gr::duplicated(&[2, 3]).unwrap();
    assert_eq!((pw.raw(&qv(&[1])).unwrap(), pw.quotient(&qv(&[1])).unwrap().value), (qi(5), qi(3)));
}

#[test]
fn farkas_gap_witness() {
    let (x, u, gap) = gr::duplicated(&[1, 1]).unwrap().verify_vertex_farkas(&gr::dup_farkas()).unwrap();
    assert_eq!((x, u, gap), (qv(&[1]), qv(&[-1]), (qi(2), qi(1))));
}

#[test]
fn vertex_table_needs_every_sign() {
    let p = gr::opposite().unwrap();
    p.verify_vertex_table(&gr::opp_table()).unwrap();
    for drop in 0..4 {
        let mut t = gr::opp_table();
        t.remove(drop);
        assert!(matches!(p.verify_vertex_table(&t), Err(e) if e.is_refusal()));
    }
}

#[test]
fn line2_norms_and_four_thirds() {
    let w = qv(&[1, 1]);
    let norms: Vec<Q> = [qi(0), qr(1, 2), qi(1), qi(2), qi(-1)].into_iter().map(|h| gr::verify_splitting(&gr::line2(h), &w).unwrap()).collect();
    assert_eq!(norms, qv(&[1, 1, 1, 3, 3]));
    assert_eq!(gr::verify_splitting(&gr::line3_uniform(), &qv(&[1, 1, 1])).unwrap(), qr(4, 3));
    let ones = vec![qi(1); 13];
    for tau in [qi(0), qi(1), qr(1333, 1000), qr(4, 3) - qr(1, 1_000_000)] {
        assert!(gr::verify_farkas(&gr::thirteen_rows(&tau), &ones).unwrap() < qi(0));
    }
    assert!(gr::verify_farkas(&gr::thirteen_rows(&qr(4, 3)), &ones).is_err());
}

#[test]
fn closure_premium() {
    let r = gr::solve_window(&carrier(&gr::premium_spec()), &qv(&gr::PREMIUM_OMEGA)).unwrap();
    assert_eq!((r.v_star, r.v_closed, r.premium), (qi(4), qr(16, 3), qr(4, 3)));
    assert_eq!(r.status, "ActiveClosureFailure");
    // With unit pendant weights the pendant cycle is cheap and v* drops below 4.
    let cheap: gr::CarrierSpec = (4, vec![(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 1), (3, 1, 1)], vec![vec![0, 1, 2]]);
    let rc = gr::solve_window(&carrier(&cheap), &qv(&gr::PREMIUM_OMEGA)).unwrap();
    assert!(rc.v_star < qi(4));
}

#[test]
fn review_counterexample() {
    let r = gr::solve_window(&carrier(&gr::review_spec()), &qv(&gr::REVIEW_OMEGA)).unwrap();
    assert_eq!((r.v_star, r.v_closed, r.b1, r.status), (qi(3), qi(3), 2, "ClosedResidual"));
}

#[test]
fn policy() {
    assert_eq!(gr::one_cell(32).unwrap().phi, Q::new(BigInt::from(1), BigInt::from(1u64 << 32)));
    assert!(gr::r_cl(&qi(0), &qi(0)).is_err());
}

#[test]
fn no_uniform_decrement_for_every_epsilon() {
    // Far below any fixed step window: the refusing step is computed from epsilon.
    let tiny = Q::new(BigInt::from(3), BigInt::from(1) << 200);
    let eps_list = [Q::new(BigInt::from(1), BigInt::from(10u64.pow(9))), Q::new(BigInt::from(1), BigInt::from(1u64 << 41)), tiny, qr(5, 7), qi(3)];
    for eps in eps_list {
        let err = gr::uniform_decrement(&eps).unwrap_err();
        assert!(err.is_refusal());
        let msg = err.message();
        assert!(msg.starts_with("no uniform decrement"), "{msg}");
        let n: i64 = msg.rsplit("step ").next().unwrap().parse().unwrap();
        let (a, b) = (gr::one_cell_phi(n).unwrap(), gr::one_cell_phi(n + 1).unwrap());
        assert!(&a - &b < eps);
        assert!(b < a);
    }
}

#[test]
fn each_refusal_fires_its_own_guard() {
    let refusals: Vec<_> = results().iter().filter(|r| !r.expect_accept).collect();
    assert!(refusals.len() >= 60);
    let off: Vec<_> = refusals.iter().filter(|r| !r.detail.as_str().unwrap().starts_with("refused: ")).map(|r| &r.case).collect();
    assert!(off.is_empty(), "{off:?}");
}

#[test]
fn sandwich_needs_image_condition() {
    let zero = vec![vec![qi(0)]];
    let err = gr::sandwich_bounds(&zero, &zero, &qv(&[1]), &qv(&[1]), &qi(1)).unwrap_err();
    assert!(err.is_refusal() && err.message().contains("left inequality"));
    assert_eq!(gr::sandwich(&gr::line2(qi(2)), &qv(&[1, 1]), &qv(&[1, 0])).unwrap(), (qi(1), qi(3), qi(3)));
}

#[test]
fn sign_vectors_refuse_non_signs() {
    let p = gr::opposite().unwrap();
    assert!(matches!(p.target(&[0, 1]), Err(e) if e.is_refusal()));
    assert!(matches!(p.target(&[1]), Err(e) if e.is_refusal()));
    assert_eq!(p.target(&[1, -1]).unwrap(), qv(&[0]));
}

#[test]
fn cli_json() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_gamma_reconciliation")).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let data = parse(&String::from_utf8_lossy(&out.stdout)).unwrap();
    assert_eq!(data.at("ok").as_bool(), Some(true));
    assert_eq!(data.at("label").as_str(), Some("FINITE_COMPUTATION"));
}
