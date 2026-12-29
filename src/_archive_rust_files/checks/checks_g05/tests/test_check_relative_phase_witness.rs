#![cfg(feature = "grp_c")]
//! Tests for `check_relative_phase_witness`. FINITE_COMPUTATION at the stated bounds.
//! Ported from tests/test_check_relative_phase_witness.py; every test is kept.

use checks_g05::jsonw::J;
use checks_g05::relative_phase_witness as m;
use num_rational::Ratio;
use std::sync::OnceLock;

fn res() -> &'static m::RunResult {
    static R: OnceLock<m::RunResult> = OnceLock::new();
    R.get_or_init(|| m::run_checks(&m::expected()))
}

fn ji(x: i64) -> J {
    J::i(x)
}
fn jl(xs: &[i64]) -> J {
    J::arr(xs.iter().map(|&x| ji(x)))
}

#[test]
fn overall() {
    assert!(res().ok, "{:?}", res().mismatches);
    assert_eq!(m::LABEL, "FINITE_COMPUTATION");
}

#[test]
fn counts_match_expected() {
    let exp = m::expected();
    assert_eq!(exp.len(), 38);
    for (k, v) in exp {
        assert_eq!(res().counts.get(&k), Some(&v), "{k}");
    }
}

#[test]
fn laws_on_named_pairs() {
    let p = ((3, 4), (5, 0));
    assert_eq!(m::weights(p), (25, 25));
    assert_eq!(m::rel(p), (15, -20));
    assert_eq!(m::mix(p), 25 + 25 + 2 * 15);
    assert_eq!(m::quad(p), 25 + 25 - 2 * (-20));
    let q = ((3, -4), (5, 0));
    assert_eq!((m::weights(q), m::mix(q)), (m::weights(p), m::mix(p)));
    assert_eq!((m::quad(p), m::quad(q)), (90, 10));
}

#[test]
fn negative_decoders_refused() {
    let mut pts: Vec<m::Pair> = Vec::new();
    for a in -1..2 {
        for b in -1..2 {
            for c in -1..2 {
                for d in -1..2 {
                    pts.push(((a, b), (c, d)));
                }
            }
        }
    }
    assert!(!m::decoder_exists(&pts, m::weights, m::mix));
    assert!(!m::decoder_exists(&pts, |t| (m::weights(t), m::mix(t)), m::quad));
    assert!(!m::decoder_exists(&pts, m::r3, |t| (t.0).0));
    assert!(m::decoder_exists(&pts, m::r3, m::rel));
    assert!(res().negatives_refused);
}

#[test]
fn cyclotomic_arithmetic() {
    // zeta^12 = 1, zeta^6 = -1, zeta + zeta^-1 squares to 3
    assert_eq!(m::zeta12(12), m::ONE);
    assert_eq!(m::zeta12(6), [-1, 0, 0, 0]);
    let root3 = m::cadd(m::zeta12(1), m::zeta12(11));
    assert_eq!(m::cmul(root3, root3), [3, 0, 0, 0]);
    // |1 + zeta^k|^2 for k = 0, 2, 3, 4, 6 are the integers 4, 3, 2, 1, 0
    let got: Vec<i64> = [0, 2, 3, 4, 6].iter().map(|&k| m::intensity12(&[0, k])[0]).collect();
    assert_eq!(got, vec![4, 3, 2, 1, 0]);
}

#[test]
fn cost_against_independent_median_rule() {
    // independent path: for fixed lifts the best common value is a median, so the cost
    // is max - min for three labels; then minimise over lifts in -2..2
    for n in [6i64, 12] {
        for j in 0..n {
            for k in 0..n {
                let mut best = i64::MAX;
                for s0 in -2..3 {
                    for s1 in -2..3 {
                        for s2 in -2..3 {
                            let xs = [n * s0, j + n * s1, k + n * s2];
                            best = best.min(xs.iter().max().unwrap() - xs.iter().min().unwrap());
                        }
                    }
                }
                assert_eq!(m::lifted_cost_search(&[0, j, k], n, &mut 0, None), best, "{n} {j} {k}");
                assert_eq!(m::lifted_cost_closed(&[0, j, k], n), best, "{n} {j} {k}");
            }
        }
    }
}

#[test]
fn witness_triples() {
    assert_eq!(res().counts["witness_A"], jl(&[2, 3]));
    assert_eq!(res().counts["witness_B"], jl(&[2, 4]));
    let mut t = 0;
    assert!(!m::verify_cost_claim(&[0, 0, 2], 6, 1, &mut t, None));
    assert!(m::verify_cost_claim(&[0, 0, 2], 6, 1, &mut t, Some(3)));
    assert_eq!(m::intensity6_eisenstein(&[0, 0, 2]), 3);
    assert_eq!(m::intensity6_eisenstein(&[0, 1, 2]), 4);
}

#[test]
fn fixed_lift_minima_differ_while_global_minima_agree() {
    // the reading "equal minima under each fixed lift" is refused: first phase lifted
    // by one turn gives labels (6, 0, 2) and (6, 1, 2) with minima 6 and 5, by an
    // independent rule (the best common value of three labels is their median)
    assert_eq!(res().counts["fixed_lift_minima_first_phase_one_turn"], jl(&[6, 5]));
    for (labels, want) in [([6i64, 0, 2], 6i64), ([6, 1, 2], 5)] {
        let mut s = labels;
        s.sort();
        let med = s[1];
        assert_eq!(labels.iter().map(|x| (x - med).abs()).sum::<i64>(), want);
        assert_eq!(m::fixed_lift_minimum(&labels, &mut 0), want);
    }
    let mut t = 0;
    assert_eq!(m::lifted_cost_search(&[0, 0, 2], 6, &mut t, None), 2);
    assert_eq!(m::lifted_cost_search(&[0, 1, 2], 6, &mut t, None), 2);
    assert_eq!(res().counts["refused_claims"], ji(6));
}

#[test]
fn three_readouts_do_not_fix_the_pair_up_to_units() {
    let (p, q): (m::Pair, m::Pair) = (((5, 0), (5, 0)), ((3, 4), (3, 4)));
    assert_eq!(m::r3(p), ((25, 25), 100, 50));
    assert_eq!(m::r3(q), m::r3(p));
    assert_eq!(m::rel(p), m::rel(q));
    let units = [(1, 0), (0, 1), (-1, 0), (0, -1)];
    assert!(!units.iter().any(|&u| (m::gmul(u, p.0), m::gmul(u, p.1)) == q));
    assert_eq!(res().counts["equal_readouts_outside_unit_orbit"], ji(1));
}

#[test]
fn intensity_against_rational_cosines() {
    // third path for order 6: |sum|^2 = 3 + 2 * sum of cos of pairwise differences,
    // with cos(k * 60 degrees) in {1, 1/2, -1/2, -1}
    type Fr = Ratio<i64>;
    let cos6 = [Fr::new(1, 1), Fr::new(1, 2), Fr::new(-1, 2), Fr::new(-1, 1), Fr::new(-1, 2), Fr::new(1, 2)];
    for j in 0..6i64 {
        for k in 0..6i64 {
            let c = |d: i64| cos6[d.rem_euclid(6) as usize];
            let val = Fr::from_integer(3) + Fr::from_integer(2) * (c(j) + c(k) + c(k - j));
            assert_eq!(Fr::from_integer(m::intensity6_eisenstein(&[0, j, k])), val, "{j} {k}");
        }
    }
}

#[test]
fn main_report() {
    let (out, rc) = m::report(res());
    assert_eq!(rc, 0);
    assert!(out.contains("PASS"));
    assert!(out.contains("FINITE_COMPUTATION"));
    let parsed: serde_json::Value = serde_json::from_str(out.lines().next().unwrap()).unwrap();
    assert_eq!(parsed["cost"], 191022);
    assert_eq!(parsed["bound"], m::BOUND);
}

#[test]
fn binary_exit_status() {
    let p = std::process::Command::new(env!("CARGO_BIN_EXE_check_relative_phase_witness")).output().unwrap();
    assert_eq!(p.status.code(), Some(0));
    assert!(String::from_utf8(p.stdout).unwrap().trim_end().ends_with("PASS"));
}

#[test]
fn mutation() {
    for key in [
        "weights_mix_fibres_quad_not_constant",
        "two_path_distinct_intensity",
        "n12_distinct_intensity",
        "witness_B",
        "refused_claims",
        "fixed_lift_minima_first_phase_one_turn",
    ] {
        let mut exp = m::expected();
        let new = match &exp[key] {
            J::Int(i) => J::Int(i + 1),
            J::Arr(a) => {
                let mut a = a.clone();
                a[0] = match &a[0] {
                    J::Int(i) => J::Int(i + 1),
                    other => panic!("unexpected entry {other:?}"),
                };
                J::Arr(a)
            }
            other => panic!("unexpected expectation {other:?}"),
        };
        exp.insert(key.to_string(), new);
        let r = m::run_checks(&exp);
        assert!(!r.ok);
        assert!(r.mismatch_names().contains(&key.to_string()), "{key}");
    }
}
