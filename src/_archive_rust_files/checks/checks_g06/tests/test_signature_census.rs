//! Tests for the brute-force replay of the retention and functional signature
//! censuses. FINITE_COMPUTATION.

use checks_g06::signature_census as sc;
use std::collections::BTreeSet;

#[test]
fn every_case_passes() {
    let cases = sc::run_cases().unwrap();
    assert_eq!(cases.len(), 13);
    for r in cases {
        assert!(r.ok, "{}: {}", r.case, r.detail);
    }
}

#[test]
fn counts() {
    let (all_r, all_f) = (sc::all_r(), sc::all_f());
    assert_eq!((all_r.len(), all_f.len()), (64, 32));
    assert_eq!(all_r.iter().collect::<BTreeSet<_>>().len(), 64);
    assert_eq!(all_f.iter().collect::<BTreeSet<_>>().len(), 32);
    assert_eq!(all_r.iter().filter(|s| sc::rcrit(s)).count(), 19);
    assert_eq!(all_f.iter().filter(|s| sc::fcrit(s)).count(), 20);
    assert_eq!(all_r.iter().filter(|s| !s[0] && sc::rcrit(s)).count(), 1);
    assert_eq!(all_r.iter().filter(|s| s[0] && !s[5] && sc::rcrit(s)).count(), 4);
    assert_eq!(all_f.iter().filter(|s| !s[4] && !s[0]).count(), 8);
    assert_eq!(all_f.iter().filter(|s| s[0] && s[1] && !s[2]).count(), 4);
}

#[test]
fn valid_control() {
    // cycle on three states, raw [0,0,1]: dynamics separate states 0 and 1
    let sig = sc::retention_signature(&[0, 0, 1], &[0, 0, 1], &[vec![1, 2, 0]]).unwrap();
    assert_eq!(sig, [true, true, false, false, true, true]);
    assert!(sc::rcrit(&sig));
    // same reports with identity dynamics: not minimal
    let sig = sc::retention_signature(&[0, 0, 1], &[0, 0, 1], &[vec![0, 1, 2]]).unwrap();
    assert_eq!(sig, [true, true, false, false, false, false]);
}

#[test]
fn obstructed_signatures_are_never_seen() {
    let (_small, seen_r, bad_r) = sc::search_retention().unwrap();
    let (seen_f, bad_f) = sc::search_functional().unwrap();
    assert!(bad_r.is_empty());
    assert!(bad_f.is_empty());
    // observable, no tolerance, not minimal; inactive and not reversible
    for sig in [[true, true, true, false, false, true], [true, false, true, false, true, false]] {
        assert!(!sc::rcrit(&sig));
        assert!(!seen_r.contains(&sig));
    }
    // linked, presentation-stable, report-unstable; no blind spot and not linked
    for sig in [[true, true, false, true, true], [false, false, false, false, false]] {
        assert!(!sc::fcrit(&sig));
        assert!(!seen_f.contains(&sig));
    }
    // the search finds exactly the accepted tuples, so every rejected tuple is unseen
    assert_eq!(seen_r, sc::all_r().into_iter().filter(sc::rcrit).collect::<BTreeSet<_>>());
    assert_eq!(seen_f, sc::all_f().into_iter().filter(sc::fcrit).collect::<BTreeSet<_>>());
}

#[test]
fn witness_tables_read_from_lean_source() {
    let text = sc::lean_source_text().unwrap();
    assert_eq!(sc::parse_lean_table("rreports", Some(&text)).unwrap().len(), 8);
    assert_eq!(sc::parse_lean_table("fdata", Some(&text)).unwrap().len(), 10);
    assert_eq!(
        sc::lookup(&sc::parse_lean_table("rreports", Some(&text)).unwrap(), &[true, false, true]).unwrap(),
        (vec![0, 0, 1, 2], vec![0, 0, 1])
    );
    // reading the file itself gives the same tables
    assert_eq!(sc::parse_lean_table("fdata", None).unwrap(), sc::parse_lean_table("fdata", Some(&text)).unwrap());
    for rule in sc::LEAN_RULES {
        assert_eq!(text.matches(rule).count(), 1, "{rule}");
    }
    // a changed Lean table entry is seen by the replay
    let old = "| true, true, false, true => ([0, 0, 0], [2, 2, 2])";
    assert_eq!(text.matches(old).count(), 1);
    let mutated = text.replace(old, "| true, true, false, true => ([0, 0, 1], [2, 2, 2])");
    let sig = [true, false, true, true, true];
    let replay = |source: &str| {
        let (q, s, t, b) = sc::lean_fwit(&sig, Some(source)).unwrap();
        sc::functional_signature(&q, &s, &t, &b).unwrap()
    };
    assert_eq!(replay(&text), sig);
    assert_ne!(replay(&mutated), sig);
    assert!(sc::parse_lean_table("no_such_table", Some(&text)).is_err());
    // a wildcard arm matches both values, and a key of the wrong width matches nothing
    let fdata = sc::parse_lean_table("fdata", Some(&text)).unwrap();
    assert_eq!(sc::lookup(&fdata, &[false, true, true, false]).unwrap(), (vec![0, 1], vec![0, 1]));
    assert_eq!(sc::lookup(&fdata, &[false, false, true, true]).unwrap(), (vec![0, 1], vec![0, 1]));
    assert!(sc::lookup(&fdata, &[false, true, true]).is_err());
}

#[test]
fn refusals() {
    assert!(sc::retention_signature(&[0, 0], &[0, 1], &[vec![0, 1]]).is_err());
    assert!(sc::functional_signature(&[0], &[0], &[1], &[0]).is_err());
    assert!(sc::implication_countermodel("retention", &[], (6, true)).is_err());
    assert!(sc::implication_countermodel("retention", &[], (-1, true)).is_err());
    // a negative label is refused (the Python test passed a bool as a label here)
    assert!(sc::retention_signature(&[-1, 0], &[0, 0], &[vec![0, 1]]).is_err());
    assert!(sc::retention_signature(&[0, 1], &[0, 1], &[vec![0, -1]]).is_err());
}

#[test]
fn implication_countermodel_is_accepted() {
    let sig = sc::implication_countermodel("retention", &[(1, true)], (2, true)).unwrap().unwrap();
    let sig: sc::RSig = sig.try_into().unwrap();
    assert!(sc::rcrit(&sig));
    assert!(sig[1] && !sig[2]);
    assert_eq!(sc::implication_countermodel("functional", &[(0, true), (1, true)], (2, true)).unwrap(), None);
}

#[test]
fn mutated_witness_table_detected() {
    let sig = [true, true, false, true, true, true];
    let (raw, rec, cols) = sc::lean_rwit(&sig, None).unwrap();
    assert_eq!(sc::retention_signature(&raw, &rec, &cols).unwrap(), sig);
    // identity dynamics loses minimality
    let cols = vec![(0..raw.len() as i64).collect::<Vec<_>>()];
    assert_ne!(sc::retention_signature(&raw, &rec, &cols).unwrap(), sig);
}

#[test]
fn cli_json() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_signature_census"))
        .arg("--json")
        .current_dir(codex_check_common::repo_root())
        .output()
        .unwrap();
    let stdout = String::from_utf8_lossy(&out.stdout);
    assert_eq!(out.status.code(), Some(0), "{stdout}{}", String::from_utf8_lossy(&out.stderr));
    let data: serde_json::Value = serde_json::from_str(&stdout).unwrap();
    assert_eq!(data["ok"], serde_json::Value::Bool(true));
    assert_eq!(data["label"], "FINITE_COMPUTATION");
    assert_eq!(data["cases"].as_array().unwrap().len(), 13);
}

#[test]
fn cli_refuses_an_unknown_argument() {
    let out = std::process::Command::new(env!("CARGO_BIN_EXE_check_signature_census")).arg("--nope").output().unwrap();
    assert_eq!(out.status.code(), Some(2));
}
