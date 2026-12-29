#![cfg(feature = "grp_a")]
//! Tests for `check_snf_certificates` (Smith certificates with supplied inverses, rank
//! certificates over Q, integral homology, UCT, Bockstein, flat Z/n classes, observer
//! soundness). FINITE_COMPUTATION.
//!
//! Ported from tests/test_snf_certificates.py. Nothing is dropped from the test file; the
//! three float/bool controls of the script itself have no Rust counterpart (see the module).

use checks_g05::cycle_balance_phi1 as cb;
use checks_g05::snf_certificates as sc;
use codex_check_common::repo_path;
use std::process::Command;

const BIN: &str = env!("CARGO_BIN_EXE_check_snf_certificates");
const LEAN: &str = "fm/lean/Math/WitnessedDifference/SmithCertificate.lean";
const WDP2: &str = "fm/lean/Math/WitnessedDifference/WdpBatch2.lean";

/// The rows of `def <name> : List (List Int) :=` up to the next `/-`: every bracket group
/// that holds only digits, minus signs, commas and spaces.
fn lean_table(text: &str, name: &str) -> cb::IMat {
    let head = format!("def {name} : List (List Int) :=");
    let after = text.split(&head).nth(1).unwrap_or_else(|| panic!("{name} not found"));
    let block = after.split("/-").next().unwrap();
    let bytes = block.as_bytes();
    let mut rows = Vec::new();
    let mut i = 0;
    while i < bytes.len() {
        if bytes[i] == b'[' {
            let start = i + 1;
            let mut j = start;
            while j < bytes.len() && (bytes[j].is_ascii_digit() || matches!(bytes[j], b'-' | b',' | b' ')) {
                j += 1;
            }
            if j > start && j < bytes.len() && bytes[j] == b']' {
                let row: Vec<i64> = block[start..j].split(',').map(|x| x.trim().parse().unwrap()).collect();
                rows.push(row);
                i = j + 1;
                continue;
            }
        }
        i += 1;
    }
    assert!(!rows.is_empty(), "{name}: no rows parsed");
    cb::imat(&rows)
}

fn read(rel: &str) -> String {
    std::fs::read_to_string(repo_path(rel)).unwrap_or_else(|e| panic!("{rel}: {e}"))
}

#[test]
fn every_case() {
    let res = sc::run_cases();
    for r in &res {
        assert!(r.ok, "{}: {}", r.case, r.detail);
    }
    assert_eq!(res.iter().filter(|r| r.expect == "accept").count(), 14);
    assert_eq!(res.iter().filter(|r| r.expect == "refuse").count(), 15);
}

#[test]
fn lean_rp2_tables_pass_the_verifier() {
    let lean = read(LEAN);
    let a = lean_table(&read(WDP2), "rp2Delta1Table");
    assert_eq!((a.len(), a[0].len()), (10, 15));
    let cert = sc::Certificate {
        u: lean_table(&lean, "rp2U"),
        l: lean_table(&lean, "rp2L"),
        v: lean_table(&lean, "rp2V"),
        r: lean_table(&lean, "rp2R"),
        d: lean_table(&lean, "rp2D"),
    };
    let ds = sc::verify_certificate(&a, &cert).unwrap();
    let mut want = cb::ivec(&[1; 9]);
    want.push(cb::z(2));
    assert_eq!(ds, want);
    // the Lean loop013 is not in the image of d2 = (delta^1)^T; twice it is
    let d2 = sc::transpose(&a);
    let mut z = vec![0i64; 15];
    z[0] = 1;
    z[6] = 1;
    z[2] = -1;
    let c2 = sc::emit_certificate(&d2).unwrap();
    assert!(!sc::image_membership(&d2, &c2, &cb::ivec(&z)).unwrap().is_member());
    let z2: Vec<i64> = z.iter().map(|x| 2 * x).collect();
    assert!(sc::image_membership(&d2, &c2, &cb::ivec(&z2)).unwrap().is_member());
}

#[test]
fn lean_flat_counts_match_formula() {
    type Cell = (usize, Vec<(usize, usize)>, Vec<sc::Face>);
    let cell = |name: &str| -> Cell {
        match name {
            "rp2" => (1, vec![(0, 0)], vec![vec![(0, 2)]]),
            "klein" => (1, vec![(0, 0), (0, 0)], vec![vec![(1, 2)]]),
            "torus" => (1, vec![(0, 0), (0, 0)], vec![vec![]]),
            "m3" => (1, vec![(0, 0)], vec![vec![(0, 3)]]),
            "m4" => (1, vec![(0, 0)], vec![vec![(0, 4)]]),
            _ => unreachable!(),
        }
    };
    let lean_values = [
        (("rp2", 2), 2),
        (("rp2", 3), 1),
        (("rp2", 4), 2),
        (("klein", 2), 4),
        (("klein", 3), 3),
        (("klein", 4), 8),
        (("torus", 3), 9),
        (("m3", 3), 3),
        (("m3", 2), 1),
        (("m4", 4), 4),
        (("m4", 2), 2),
    ];
    for ((name, n), v) in lean_values {
        let (vs, e, f) = cell(name);
        assert_eq!(sc::flat_count_formula(vs, &e, &f, n).unwrap(), cb::z(v), "{name} {n}");
        assert_eq!(sc::flat_count_brute(vs, &e, &f, n) as i64, v, "{name} {n}");
    }
}

#[test]
fn bockstein_values_match_lean() {
    let rp2 = [cb::imat(&[[0]]), cb::imat(&[[2]])];
    let klein = [cb::imat(&[[0, 0]]), cb::imat(&[[0], [2]])];
    let m4 = [cb::imat(&[[0]]), cb::imat(&[[4]])];
    assert_eq!(sc::bockstein(&rp2, 1, &[1]).unwrap(), vec![1]);
    assert_eq!(sc::bockstein(&klein, 1, &[1, 0]).unwrap(), vec![0]);
    assert_eq!(sc::bockstein(&klein, 1, &[0, 1]).unwrap(), vec![1]);
    assert_eq!(sc::bockstein(&m4, 1, &[1]).unwrap(), vec![0]);
}

#[test]
fn rank_certificate_rational() {
    let m = vec![vec![cb::qf(1, 2), cb::q(1)], vec![cb::q(1), cb::q(2)]];
    let c = sc::emit_rank_certificate(&m).unwrap();
    assert_eq!(sc::verify_rank_certificate(&m, &c).unwrap(), 1);
    let zero_m = cb::qmat(&[[0, 0]]);
    let zero = sc::emit_rank_certificate(&zero_m).unwrap();
    assert_eq!(zero.r, 0);
    assert_eq!(sc::verify_rank_certificate(&zero_m, &zero).unwrap(), 0);
}

#[test]
fn refusals_are_refusals() {
    let one = cb::imat(&[[1]]);
    let c = sc::Certificate { u: cb::imat(&[[2]]), l: one.clone(), v: one.clone(), r: one, d: cb::imat(&[[4]]) };
    assert!(sc::verify_certificate(&cb::imat(&[[2]]), &c).is_err());
    let q1 = cb::qmat(&[[1]]);
    let rc = sc::RankCertificate { r: 1, u: q1.clone(), v: q1.clone(), l: vec![vec![cb::qf(1, 2)]], rr: q1.clone() };
    assert!(sc::verify_rank_certificate(&q1, &rc).is_err());
}

#[test]
fn simplicial_shapes_and_gf2_rank() {
    let (dims, ds) = sc::complex_data("torus").unwrap();
    assert_eq!(dims, vec![7, 21, 14]);
    assert_eq!((ds[0].len(), ds[0][0].len(), ds[1].len(), ds[1][0].len()), (7, 21, 21, 14));
    assert!(cb::mat_mul(&ds[0], &ds[1]).iter().all(|r| r.iter().all(|x| *x == cb::z(0))));
    assert_eq!(sc::rank2(&cb::imat(&[[1, 1], [1, -1]])), 1);
    assert_eq!(sc::rank2(&cb::imat(&[[1, 0], [0, 1]])), 2);
}

#[test]
fn cli_exit_status() {
    let p = Command::new(BIN).arg("--json").output().unwrap();
    let out = String::from_utf8(p.stdout).unwrap();
    assert_eq!(p.status.code(), Some(0), "{out}");
    assert!(out.contains("\"ok\": true"), "{out}");
    let p = Command::new(BIN).output().unwrap();
    let out = String::from_utf8(p.stdout).unwrap();
    assert!(out.contains("29/29 cases ok (14 valid accepted, 15 adversarial refused)"), "{out}");
}
