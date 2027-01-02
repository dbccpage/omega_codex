//! Real subprocess checks for gluing receipts. AuthorityEffect: None.
use serde_json::{json, Value};
use std::io::Write;
use std::path::Path;
use std::process::{Command, Stdio};

const BIN: &str = env!("CARGO_BIN_EXE_woland_gluing_check");

fn run(wal: Option<&Path>, extra: &[&str], input: &str) -> (i32, Value) {
    let mut command = Command::new(BIN);
    if let Some(path) = wal {
        command.arg("--wal").arg(path);
    }
    command
        .args(extra)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped());
    let mut child = command.spawn().unwrap();
    child
        .stdin
        .take()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let stdout = String::from_utf8(output.stdout).unwrap();
    assert_eq!(stdout.lines().count(), 1, "{stdout:?}");
    (
        output.status.code().unwrap(),
        serde_json::from_str(&stdout).unwrap(),
    )
}

fn refusal(code: &str) -> Value {
    json!({"schema_version":"omega.woland.teamwork-gluing.v1", "status":"REFUSED", "code":code, "authority_effect":"None"})
}

#[test]
fn gluing_check_bin_reports_an_obstruction() {
    let dir = tempfile::tempdir().unwrap();
    let (exit, receipt) = run(
        Some(&dir.path().join("wal")),
        &["--declare", "k"],
        r#"{"claims":[{"layer":"a","constant_name":"k","canonical_value":"1"},{"layer":"b","constant_name":"k","canonical_value":"2"}]}"#,
    );
    assert_eq!(exit, 1);
    assert_eq!(
        receipt,
        json!({"schema_version":"omega.woland.teamwork-gluing.v1", "status":"OBSTRUCTION", "code":"TEAMWORK_GLUING_OBSTRUCTION", "glued_constants":{}, "conflicts":[{"constant_name":"k", "first_layer":"a", "first_value":"1", "conflicting_layer":"b", "conflicting_value":"2"}], "authority_effect":"None"})
    );
}

#[test]
fn gluing_check_bin_reports_agreement() {
    let dir = tempfile::tempdir().unwrap();
    let (exit, receipt) = run(
        Some(&dir.path().join("wal")),
        &["--declare", "k"],
        r#"{"claims":[{"layer":"a","constant_name":"k","canonical_value":"1"}]}"#,
    );
    assert_eq!(
        (exit, receipt),
        (
            0,
            json!({"schema_version":"omega.woland.teamwork-gluing.v1", "status":"COMPATIBLE", "glued_constants":{"k":"1"}, "conflicts":[], "authority_effect":"None"})
        )
    );
}

#[test]
fn gluing_check_bin_refuses_bad_arguments() {
    let dir = tempfile::tempdir().unwrap();
    for (wal, args) in [
        (None, vec!["--declare", "k"]),
        (Some(dir.path()), vec!["--unexpected"]),
        (Some(dir.path()), vec!["--declare", "--bogus"]),
        (Some(dir.path()), vec![]),
    ] {
        assert_eq!(
            run(wal, &args, r#"{"claims":[]}"#),
            (2, refusal("GLUING_CHECK_USAGE"))
        );
    }
    assert_eq!(
        run(
            None,
            &["--wal", "--bogus", "--declare", "k"],
            r#"{"claims":[]}"#
        ),
        (2, refusal("GLUING_CHECK_USAGE"))
    );
}

#[test]
fn gluing_check_bin_refuses_invalid_input_and_unknown_fields() {
    let dir = tempfile::tempdir().unwrap();
    for input in [
        "not json",
        r#"{"claims":[],"extra":1}"#,
        r#"{"claims":[{"layer":"a","constant_name":"k","canonical_value":"1","extra":1}]}"#,
    ] {
        assert_eq!(
            run(Some(&dir.path().join("wal")), &["--declare", "k"], input),
            (2, refusal("GLUING_CHECK_INPUT_INVALID"))
        );
    }
}

#[test]
fn gluing_check_bin_refuses_undeclared() {
    let dir = tempfile::tempdir().unwrap();
    let wal = dir.path().join("wal");
    let result = run(
        Some(&wal),
        &["--declare", "k"],
        r#"{"claims":[{"layer":"a","constant_name":"other","canonical_value":"1"}]}"#,
    );
    assert_eq!(result, (2, refusal("TEAMWORK_GLUING_CONSTANT_UNDECLARED")));
    assert!(!wal.exists());
}

#[test]
fn gluing_check_bin_refuses_oversized_input() {
    let dir = tempfile::tempdir().unwrap();
    let prefix = r#"{"claims":[{"layer":"a","constant_name":"k","canonical_value":""#;
    let suffix = r#""}]}"#;
    let payload = "a".repeat(65_536 - prefix.len() - suffix.len());
    let valid = format!("{prefix}{payload}{suffix}");
    assert_eq!(valid.len(), 65_536);
    let (exit, receipt) = run(Some(&dir.path().join("valid")), &["--declare", "k"], &valid);
    assert_eq!(exit, 0);
    assert_eq!(
        receipt,
        json!({"schema_version":"omega.woland.teamwork-gluing.v1", "status":"COMPATIBLE", "glued_constants":{"k":payload}, "conflicts":[], "authority_effect":"None"})
    );
    let oversized = format!(
        "{prefix}a{}{suffix}",
        &valid[prefix.len()..valid.len() - suffix.len()]
    );
    assert_eq!(oversized.len(), 65_537);
    assert_eq!(
        run(
            Some(&dir.path().join("oversized")),
            &["--declare", "k"],
            &oversized
        ),
        (2, refusal("GLUING_CHECK_INPUT_INVALID"))
    );
}
