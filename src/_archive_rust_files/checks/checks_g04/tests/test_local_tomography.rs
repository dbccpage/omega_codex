//! Tests for the local tomography checks (port of tests/test_local_tomography.py).
//! FINITE_COMPUTATION.
//!
//! Not ported: the float half of `test_rational_inputs_accepted_floats_refused` (no float
//! can be passed) and the `python -O` run of `test_checks_survive_optimize_flag`; its
//! substance, that the gate checks fail when the partial transpose is replaced by the
//! identity, is kept in `gate_checks_fail_without_the_partial_transpose`.

use checks_g04::cli::CaseRow;
use checks_g04::exact::{qi, qr, Q, Res};
use checks_g04::local_tomography as lt;
use checks_g04::pyjson::{parse, J};
use std::process::Command;
use std::sync::OnceLock;

fn results() -> &'static Vec<CaseRow> {
    static R: OnceLock<Vec<CaseRow>> = OnceLock::new();
    R.get_or_init(lt::run_cases)
}

fn detail(case: &str) -> &J {
    &results().iter().find(|r| r.case == case).unwrap().detail
}

#[test]
fn every_case_ok() {
    for r in results() {
        assert!(r.ok, "{}: {:?}", r.case, r.detail);
    }
}

#[test]
fn case_counts() {
    assert_eq!(results().iter().filter(|r| r.expect_accept).count(), 9);
    assert_eq!(results().iter().filter(|r| !r.expect_accept).count(), 7);
}

#[test]
fn dimension_identity_and_selection() {
    let k = |d, n| lt::k_dim(d, n).unwrap();
    for d in [1, 2, 4] {
        assert_eq!(k(d, 4) == k(d, 2) * k(d, 2), d == 2);
    }
    assert_eq!((k(1, 4), k(4, 4), k(2, 4)), (10, 28, 16));
    assert_eq!(k(0, 6), 6); // d = 0 is the second unrestricted solution
}

#[test]
fn real_qutrit_deficit() {
    let k = |d, n| lt::k_dim(d, n).unwrap();
    assert_ne!(k(1, 9), k(1, 3) * k(1, 3));
    assert_eq!(k(1, 9) - k(1, 3) * k(1, 3), 9);
}

#[test]
fn hidden_coordinates_not_tautological() {
    let loc = lt::fiducials(2).unwrap();
    let zero: lt::GM = vec![vec![lt::G::zero(); 4]; 4];
    let rho = lt::kron(&loc[0], &loc[0]);
    let (first, second) = ((rho.clone(), zero.clone()), (zero, rho));
    assert_eq!(lt::doubled_product_test(&loc[2], &loc[3], &first), lt::doubled_product_test(&loc[2], &loc[3], &second));
    assert_ne!(lt::doubled_first_summand(&first), lt::doubled_first_summand(&second));
    // a broken first-summand test that also sums the summands no longer separates
    assert_eq!(lt::trace(&lt::madd(&first.0, &first.1)), lt::trace(&lt::madd(&second.0, &second.1)));
}

#[test]
fn gate_checks_fail_without_the_partial_transpose() {
    fn identity(a: &lt::GM, _: usize, _: usize) -> Res<lt::GM> {
        Ok(a.clone())
    }
    fn broken() -> Res<J> {
        lt::case_gates_with(identity)
    }
    let rows = lt::run_cases_with_gates(broken);
    let failed: Vec<&str> = rows.iter().filter(|r| !r.ok).map(|r| r.case.as_str()).collect();
    assert_eq!(failed, ["valid:gates"]);
}

#[test]
fn span_tuples() {
    for (d, t) in lt::SPAN_EXPECT {
        assert_eq!(lt::span_report(d).unwrap(), t);
    }
    assert!(lt::span_report(3).is_err());
}

#[test]
fn witness_values_recomputed() {
    assert_eq!(detail("valid:witness").at("F_on_bell").as_str(), Some("-1/2"));
    assert_eq!(detail("valid:witness").at("F_on_mixture").as_str(), Some("0"));
}

#[test]
fn gate_values() {
    let d = detail("valid:gates");
    let got: Vec<(&str, &str)> = d.items().iter().map(|(k, v)| (k.as_str(), v.as_str().unwrap())).collect();
    assert_eq!(got, [("plus_i_ordinary", "0"), ("plus_i_twisted", "1/2"), ("plus_ordinary", "1/2"), ("plus_dephased", "1/4")]);
}

#[test]
fn real_witness_rank() {
    let d = detail("valid:real_witness");
    assert_eq!((d.at("product_span_rank").as_i64(), d.at("complement_dimension").as_i64()), (Some(9), Some(1)));
}

#[test]
fn every_delta_entry_mutation_refused() {
    let base = lt::rkron(&lt::y2(), &lt::y2());
    lt::verify_real_witness(&base).unwrap();
    for i in 0..4 {
        for j in 0..4 {
            let mut bad = base.clone();
            bad[i][j] += qi(1);
            assert!(matches!(lt::verify_real_witness(&bad), Err(e) if e.is_refusal()), "entry ({i}, {j})");
        }
    }
}

#[test]
fn tiles_without_stopper_extendible() {
    assert!(matches!(lt::verify_upb(&lt::TILES[..4]), Err(e) if e.is_refusal() && e.message().starts_with("extendible")));
    let (vecs, covers) = lt::verify_upb(&lt::TILES).unwrap();
    assert_eq!((vecs.len(), covers), (5, 32));
}

#[test]
fn rational_entries_are_exact() {
    // (1/2)|+><+| is built from exact rationals and is a trace-one idempotent
    let half: Q = qr(1, 2);
    let p = lt::scale(&half, &lt::outer(&lt::gvec(&[1, 1])));
    assert_eq!(lt::mmul(&p, &p), p);
    assert_eq!(lt::trace(&p), lt::G::int(1));
}

#[test]
fn cli_json() {
    let out = Command::new(env!("CARGO_BIN_EXE_check_local_tomography")).arg("--json").output().unwrap();
    assert_eq!(out.status.code(), Some(0), "{}", String::from_utf8_lossy(&out.stderr));
    let data = parse(&String::from_utf8_lossy(&out.stdout)).unwrap();
    assert_eq!(data.at("ok").as_bool(), Some(true));
    assert_eq!(data.at("label").as_str(), Some("FINITE_COMPUTATION"));
}
