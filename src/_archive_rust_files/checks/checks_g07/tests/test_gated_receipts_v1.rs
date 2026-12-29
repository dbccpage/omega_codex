//! Schema /1 receipts (runs of the Python suites the Rust checks replaced) are read with the
//! /1 rules and reported as GATED_RECEIPT_RECORDED_UNDER_PYTHON, never as a run of the Rust
//! check; stale Lean bytes, a wrong command, an unknown suite, or a removed Python suite whose
//! bytes cannot be read at the recorded commit are not accepted.

use checks_g07::gated_execution as ge;
use checks_g09::lean_mutation::TempDir;
use codex_check_common::sha256_hex;
use serde_json::{json, Value};
use std::path::Path;
use std::process::Command;

const RS: &str = "code/rust/src/checks/checks_fx/tests/test_fx_mutations.rs";
const PY: &str = "tests/test_fx_mutations.py";
const LEAN: &str = "lean4/Fx.lean";
const LEAN_RECEIPT: &str = "docs/fx_verification.json";

fn write(root: &Path, rel: &str, text: &str) {
    let p = root.join(rel);
    std::fs::create_dir_all(p.parent().unwrap()).unwrap();
    std::fs::write(p, text).unwrap();
}

fn sha(root: &Path, rel: &str) -> String {
    sha256_hex(&std::fs::read(root.join(rel)).unwrap())
}

fn node() -> Value {
    json!({"id": "DER-1", "artifacts": {"lean_file": LEAN, "lean_module": "Fx", "receipt_json": LEAN_RECEIPT, "rust_checks": [RS]}})
}

/// A fixture repository: the gated Rust check, the Python suite it replaced, a Lean source and
/// its receipt, and a /1 receipt of a clean gated run bound to their bytes.
fn fixture() -> TempDir {
    let tmp = TempDir::new("gated_v1");
    let root = tmp.0.as_path();
    write(root, "lean-toolchain", "leanprover/lean4:v4.33.0\n");
    write(root, RS, "#[test]\nfn t() {\n    if std::env::var(\"OMEGA_TEST_LEAN_MUTATIONS\").as_deref() != Ok(\"1\") {\n        return;\n    }\n}\n");
    write(root, PY, "import unittest\n");
    write(root, LEAN, "theorem t : True := trivial\n");
    write(root, LEAN_RECEIPT, "{\"verified\": true}\n");
    let receipt = json!({
        "schema": ge::RECEIPT_SCHEMA_V1,
        "check": PY,
        "nodes": ["DER-1"],
        "command": ["python3", "-m", "unittest", "-v", "tests.test_fx_mutations"],
        "environment": {"OMEGA_TEST_LEAN_MUTATIONS": "1"},
        "commit": "0123456789abcdef0123456789abcdef01234567",
        "worktree_clean_for_bound_files": true,
        "lean_version": "Lean (version 4.33.0, x86_64-unknown-linux-gnu, Release)",
        "python_version": "3.13.18",
        "platform": "Linux",
        "recorded_at": "2026-11-11T23:36:10+00:00",
        "exit_code": 0,
        "tests_run": 2,
        "failures": 0,
        "errors": 0,
        "skipped": 0,
        "result": "PASS",
        "bound_sha256": {LEAN_RECEIPT: sha(root, LEAN_RECEIPT), LEAN: sha(root, LEAN), PY: sha(root, PY)},
        "scope": "One execution of the gated test module with its gate set.",
    });
    write(root, &format!("{}/test_fx_mutations.json", ge::RECEIPT_DIR), &serde_json::to_string_pretty(&receipt).unwrap());
    tmp
}

fn status(root: &Path) -> Value {
    ge::classify(RS, &[node()], root)
}

#[test]
fn rewriting_receipt_pairs_its_recorded_python_suite_with_the_current_rust_target() {
    let root = codex_check_common::repo_root();
    let check = "code/rust/checks/checks_g10/tests/test_rewriting_mutations.rs";
    let receipt = root.join(ge::RECEIPT_DIR).join("test_rewriting_mutations.json");
    let data: Value = serde_json::from_slice(&std::fs::read(receipt).unwrap()).unwrap();
    assert_eq!(data["schema"], ge::RECEIPT_SCHEMA_V1);
    assert_eq!(data["nodes"], json!(["DER-182"]));
    let recorded = data["check"].as_str().unwrap();
    assert_eq!(ge::python_suite_of(check, &root).as_deref(), Some(recorded));
}

#[test]
fn current_check_layout_rejects_an_ambiguous_or_retired_only_target() {
    let tmp = fixture();
    let root = &tmp.0;
    let current = "code/rust/checks/checks_fx/tests/test_fx_mutations.rs";
    write(root, current, "");
    assert_eq!(ge::python_suite_of(current, root), None);
    std::fs::remove_file(root.join(RS)).unwrap();
    assert_eq!(ge::python_suite_of(current, root).as_deref(), Some(PY));

    let duplicate = "code/rust/checks/checks_fy/tests/test_fx_mutations.rs";
    write(root, duplicate, "");
    assert_eq!(ge::python_suite_of(current, root), None);
    std::fs::remove_file(root.join(duplicate)).unwrap();
    std::fs::remove_file(root.join(current)).unwrap();
    write(root, RS, "");
    assert_eq!(ge::python_suite_of(RS, root), None);
}

fn edit_receipt(root: &Path, f: impl FnOnce(&mut Value)) {
    let rel = format!("{}/test_fx_mutations.json", ge::RECEIPT_DIR);
    let mut r: Value = serde_json::from_str(&std::fs::read_to_string(root.join(&rel)).unwrap()).unwrap();
    f(&mut r);
    write(root, &rel, &serde_json::to_string_pretty(&r).unwrap());
}

fn git(root: &Path, args: &[&str]) {
    let out = Command::new("git").arg("-C").arg(root).args(args).output().unwrap();
    assert!(out.status.success(), "git {args:?}: {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
fn a_valid_v1_receipt_is_recorded_under_python_not_verified() {
    let tmp = fixture();
    let root = tmp.0.as_path();
    assert_eq!(ge::python_suite_of(RS, root).as_deref(), Some(PY));
    let r = status(root);
    assert_eq!(r["status"], json!(ge::PYTHON_RUN), "{r}");
    assert_eq!(r["recorded_check"], json!(PY));
    assert_eq!(r["python_suite"], json!("PRESENT"));
    assert_eq!(r["attestation"], json!(ge::SELF_REPORTED));
    let (summary, _) = ge::node_gated_execution(&node(), &[node()], root);
    assert_eq!(summary, "RECORDED_UNDER_PYTHON");
}

#[test]
fn a_current_receipt_is_checked_without_replacing_the_original() {
    let tmp = fixture();
    let root = tmp.0.as_path();
    let original = ge::receipt_path(RS, root);
    let bytes = std::fs::read(&original).unwrap();
    let current = format!("{}/current/test_fx_mutations.json", ge::RECEIPT_DIR);
    write(root, &current, "{}");

    let active = status(root);
    assert_eq!(active["receipt"], json!(current));
    assert_eq!(active["status"], json!(ge::MALFORMED));
    assert_eq!(std::fs::read(original).unwrap(), bytes);
}

#[test]
fn stale_lean_bytes_or_a_changed_python_suite_are_stale() {
    let tmp = fixture();
    let root = tmp.0.as_path();
    write(root, LEAN, "theorem t : True := by trivial\n");
    assert_eq!(status(root)["status"], json!(ge::STALE));
    let tmp = fixture();
    let root = tmp.0.as_path();
    write(root, PY, "import unittest  # changed\n");
    assert_eq!(status(root)["status"], json!(ge::STALE));
}

#[test]
fn v1_rules_are_strict() {
    for (field, value) in [
        ("command", json!(["python3", "-m", "unittest", "tests.test_fx_mutations"])),
        ("python_version", json!("three")),
        ("check", json!("tests/test_other_mutations.py")),
        ("nodes", json!(["DER-2"])),
    ] {
        let tmp = fixture();
        let root = tmp.0.as_path();
        edit_receipt(root, |r| r[field] = value.clone());
        assert_eq!(status(root)["status"], json!(ge::MALFORMED), "{field}");
    }
    // a /2 field in a /1 receipt
    let tmp = fixture();
    let root = tmp.0.as_path();
    edit_receipt(root, |r| r["rustc_version"] = json!("1.90.0"));
    assert_eq!(status(root)["status"], json!(ge::MALFORMED));
    // a failed or skipped run is not evidence of a clean one
    let tmp = fixture();
    let root = tmp.0.as_path();
    edit_receipt(root, |r| r["skipped"] = json!(1));
    assert_eq!(status(root)["status"], json!(ge::SKIPPED));
    let tmp = fixture();
    let root = tmp.0.as_path();
    edit_receipt(root, |r| {
        r["failures"] = json!(1);
        r["result"] = json!("FAIL");
    });
    assert_eq!(status(root)["status"], json!(ge::FAILED));
}

#[test]
fn a_rust_check_that_replaced_no_python_suite_cannot_use_a_v1_receipt() {
    let tmp = fixture();
    let root = tmp.0.as_path();
    // a second crate with a test of the same name makes the port mapping ambiguous
    write(root, "code/rust/src/checks/checks_fy/tests/test_fx_mutations.rs", "");
    assert_eq!(ge::python_suite_of(RS, root), None);
    assert_eq!(status(root)["status"], json!(ge::MALFORMED));
}

#[test]
fn a_removed_python_suite_is_read_at_the_recorded_commit() {
    let tmp = fixture();
    let root = tmp.0.as_path();
    // not a git repository: the removed suite's bytes cannot be read, so the receipt is stale
    std::fs::remove_file(root.join(PY)).unwrap();
    let r = status(root);
    assert_eq!(r["status"], json!(ge::STALE), "{r}");

    // a commit that holds the recorded bytes, then the suite removed from the work tree
    write(root, PY, "import unittest\n");
    git(root, &["init", "-q"]);
    git(root, &["add", "-A"]);
    git(root, &["-c", "user.name=t", "-c", "user.email=t@example.invalid", "commit", "-q", "-m", "fixture"]);
    let head = String::from_utf8(Command::new("git").arg("-C").arg(root).args(["rev-parse", "HEAD"]).output().unwrap().stdout).unwrap();
    edit_receipt(root, |r| r["commit"] = json!(head.trim()));
    std::fs::remove_file(root.join(PY)).unwrap();
    let r = status(root);
    assert_eq!(r["status"], json!(ge::PYTHON_RUN), "{r}");
    assert_eq!(r["python_suite"], json!("REMOVED"));
    assert_eq!(r["commit_binding"], json!("MATCH"));
}
