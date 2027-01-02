//! The check gate decides from the verifier's typed receipt, not its exit code.
//!
//! Each test names the defect it exists to catch: before the gate, Woland's
//! host check passed any verifier that exited 0 (review B10; VQCC E3, E10), and
//! a check could not run longer than 300 s (review B8; VQCC E2).
//! AuthorityEffect: None.

use omega_woland::check_output_gate::{evaluate, parse_contract, GateRefusal, MAX_TIMEOUT_MS};
use serde_json::Value;
use std::path::Path;
use std::process::{Command, Output};

const GATE: &str = env!("CARGO_BIN_EXE_woland_check_gate");

fn contract(require: &str, timeout_ms: u64) -> String {
    format!(
        r#"{{"schema_version":"omega.woland.check-output-contract.v1","contract_id":"test.receipt.v1","timeout_ms":{timeout_ms},"max_stdout_bytes":65536,"stdout_format":"json-object","require":{require}}}"#
    )
}

fn no_files(path: &str) -> Result<String, GateRefusal> {
    Err(GateRefusal {
        code: "RECEIPT_FILE_UNREADABLE",
        detail: path.into(),
    })
}

fn refusal_code(require: &str, stdout: &str) -> Option<&'static str> {
    let parsed = parse_contract(contract(require, 1000).as_bytes()).expect("contract parses");
    evaluate(&parsed, stdout.as_bytes(), &no_files)
        .refusal
        .map(|refusal| refusal.code)
}

#[test]
fn a_failing_receipt_is_refused_even_though_nothing_reads_an_exit_code_here() {
    let rule = r#"[{"pointer":"/status","equals":"PASS"}]"#;
    assert_eq!(
        refusal_code(rule, r#"{"status":"PASS","score":3.12e9}"#),
        None
    );
    assert_eq!(
        refusal_code(rule, r#"{"status":"FAIL"}"#),
        Some("RECEIPT_FIELD_MISMATCH")
    );
    assert_eq!(
        refusal_code(rule, r#"{"score":1}"#),
        Some("RECEIPT_FIELD_MISSING")
    );
    assert_eq!(refusal_code(rule, "PASS\n"), Some("RECEIPT_NOT_JSON"));
    assert_eq!(
        refusal_code(rule, r#"["PASS"]"#),
        Some("RECEIPT_NOT_OBJECT")
    );
}

#[test]
fn a_duplicate_key_cannot_smuggle_a_pass_past_a_fail() {
    let rule = r#"[{"pointer":"/status","equals":"PASS"}]"#;
    assert_eq!(
        refusal_code(rule, r#"{"status":"FAIL","status":"PASS"}"#),
        Some("RECEIPT_NOT_JSON")
    );
}

#[test]
fn integers_compare_by_literal_and_decimals_are_never_converted() {
    let rule = r#"[{"pointer":"/num_qubits","equals":733},{"pointer":"/score","kind":"number"}]"#;
    assert_eq!(
        refusal_code(rule, r#"{"num_qubits":733,"score":3121980520.4721045}"#),
        None
    );
    assert_eq!(
        refusal_code(rule, r#"{"num_qubits":733.0,"score":1}"#),
        Some("RECEIPT_FIELD_MISMATCH")
    );
    let kind = r#"[{"pointer":"/n","kind":"integer"}]"#;
    assert_eq!(refusal_code(kind, r#"{"n":12}"#), None);
    assert_eq!(
        refusal_code(kind, r#"{"n":12.5}"#),
        Some("RECEIPT_FIELD_KIND")
    );
}

#[test]
fn the_contract_is_closed_and_fails_closed() {
    let bad = [
        contract(r#"[]"#, 1000),
        contract(r#"[{"pointer":"/s","equals":1.5}]"#, 1000),
        contract(r#"[{"pointer":"s","equals":"x"}]"#, 1000),
        contract(r#"[{"pointer":"/s","equals":"x","kind":"string"}]"#, 1000),
        contract(
            r#"[{"pointer":"/s","equals_sha256_of_file":"../escape"}]"#,
            1000,
        ),
        contract(r#"[{"pointer":"/s","equals_sha256_of_file":"/abs"}]"#, 1000),
        contract(r#"[{"pointer":"/s","kind":"float"}]"#, 1000),
        contract(r#"[{"pointer":"/s","equals":"x"}]"#, 0),
        contract(r#"[{"pointer":"/s","equals":"x"}]"#, MAX_TIMEOUT_MS + 1),
        contract(r#"[{"pointer":"/s","equals":"x"}]"#, 1000)
            .replace(r#""stdout_format""#, r#""extra":1,"stdout_format""#),
    ];
    for text in bad {
        let refusal = parse_contract(text.as_bytes()).expect_err(&text);
        assert_eq!(refusal.code, "CONTRACT_INVALID", "{text}");
    }
    // One hour is admitted: the declared allowance is no longer capped at 300 s.
    assert!(parse_contract(
        contract(r#"[{"pointer":"/s","equals":"x"}]"#, MAX_TIMEOUT_MS).as_bytes()
    )
    .is_ok());
    assert_eq!(MAX_TIMEOUT_MS, 3_600_000);
}

fn write(dir: &Path, name: &str, text: &str) -> String {
    let path = dir.join(name);
    std::fs::write(&path, text).expect("write");
    path.to_str().expect("utf-8 path").to_owned()
}

#[cfg_attr(not(unix), allow(dead_code))]
fn gate(dir: &Path, contract_path: &str, script: &str) -> (Output, Value) {
    let output = Command::new(GATE)
        .current_dir(dir)
        .args(["--contract", contract_path, "--", "sh", "-c", script])
        .output()
        .expect("gate runs");
    let receipt = serde_json::from_slice(&output.stdout).expect("one JSON receipt");
    (output, receipt)
}

#[cfg(unix)]
#[test]
fn an_exit_zero_verifier_with_a_failing_receipt_makes_the_gate_exit_nonzero() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 10_000),
    );
    let (output, receipt) = gate(dir.path(), &path, r#"printf '{"status":"FAIL"}'; exit 0"#);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "CHECK_OUTPUT_REFUSED");
    assert_eq!(receipt["outcome"], "REJECTED");
    assert_eq!(receipt["accepted"], false);
    assert_eq!(receipt["verifier"]["exit_code"], 0);
    assert!(receipt["reason"]
        .as_str()
        .is_some_and(|r| r.starts_with("RECEIPT_FIELD_MISMATCH")));
    assert!(receipt.get("mathematical_acceptance").is_none());

    let (output, receipt) = gate(dir.path(), &path, r#"printf '{"status":"PASS"}'"#);
    assert_eq!(output.status.code(), Some(0));
    assert_eq!(receipt["gate_outcome"], "CHECK_OUTPUT_CONFIRMED");
    assert_eq!(
        receipt["verifier"]["stdout_hex"],
        hex::encode(br#"{"status":"PASS"}"#)
    );

    let (output, receipt) = gate(dir.path(), &path, r#"printf '{"status":"PASS"}'; exit 3"#);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "VERIFIER_FAILED");
}

#[cfg(unix)]
#[test]
fn a_receipt_must_speak_for_the_file_the_candidate_actually_is() {
    let dir = tempfile::tempdir().expect("tempdir");
    std::fs::write(dir.path().join("submission.npz"), b"candidate bytes").expect("write");
    let digest = omega_woland::check_output_gate::sha256_hex(b"candidate bytes");
    let path = write(
        dir.path(),
        "c.json",
        &contract(
            r#"[{"pointer":"/submission_sha256","equals_sha256_of_file":"submission.npz"}]"#,
            10_000,
        ),
    );
    let (output, receipt) = gate(
        dir.path(),
        &path,
        &format!(r#"printf '{{"submission_sha256":"{digest}"}}'"#),
    );
    assert_eq!(output.status.code(), Some(0), "{receipt}");
    let stale = "0".repeat(64);
    let (output, receipt) = gate(
        dir.path(),
        &path,
        &format!(r#"printf '{{"submission_sha256":"{stale}"}}'"#),
    );
    assert_eq!(output.status.code(), Some(1));
    assert!(receipt["reason"]
        .as_str()
        .is_some_and(|r| r.starts_with("RECEIPT_NOT_FOR_FILE")));
}

#[cfg(unix)]
#[test]
fn the_declared_allowance_kills_the_verifier_and_its_children() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 300),
    );
    // The grandchild would write `leaked` after 2 s if the process group survived.
    let started = std::time::Instant::now();
    let (output, receipt) = gate(dir.path(), &path, "(sleep 2; touch leaked) & sleep 30");
    assert!(started.elapsed().as_secs() < 10);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
    assert_eq!(receipt["verifier"]["timed_out"], true);
    std::thread::sleep(std::time::Duration::from_millis(2500));
    assert!(
        !dir.path().join("leaked").exists(),
        "a generator outlived its check"
    );
}

#[test]
fn describe_reports_the_declared_allowance_and_usage_errors_run_nothing() {
    let dir = tempfile::tempdir().expect("tempdir");
    let text = contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 1_800_000);
    let path = write(dir.path(), "c.json", &text);
    let output = Command::new(GATE)
        .args(["--contract", &path, "--describe"])
        .output()
        .expect("runs");
    assert_eq!(output.status.code(), Some(0));
    let described: Value = serde_json::from_slice(&output.stdout).expect("json");
    assert_eq!(described["timeout_ms"], 1_800_000);
    assert_eq!(
        described["contract_sha256"],
        omega_woland::check_output_gate::sha256_hex(text.as_bytes())
    );

    let bad = write(dir.path(), "bad.json", r#"{"schema_version":"nope"}"#);
    let output = Command::new(GATE)
        .args(["--contract", &bad, "--", "sh", "-c", "touch ran"])
        .current_dir(dir.path())
        .output()
        .expect("runs");
    assert_eq!(output.status.code(), Some(2));
    assert!(output.stdout.is_empty());
    assert!(!dir.path().join("ran").exists());
}

// Review of #1635 at 0d7d714 (Jeremy): three defects, one test each.

#[cfg(unix)]
#[test]
fn the_deadline_covers_output_capture_after_the_leader_exits() {
    // The leader exits at once; its background worker would print PASS after
    // 1.2 s. At 0d7d714 the gate waited for it and confirmed with elapsed 20 ms.
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 200),
    );
    let started = std::time::Instant::now();
    let (output, receipt) = gate(
        dir.path(),
        &path,
        r#"(sleep 1.2; printf '{"status":"PASS"}'; touch descendant-finished) &"#,
    );
    assert!(
        started.elapsed() < std::time::Duration::from_millis(1100),
        "{receipt}"
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
    assert_eq!(receipt["verifier"]["timed_out"], true);
    std::thread::sleep(std::time::Duration::from_millis(1500));
    assert!(
        !dir.path().join("descendant-finished").exists(),
        "the group survived its deadline"
    );
}

#[cfg(unix)]
#[test]
fn nothing_the_verifier_started_outlives_a_confirmed_check() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 10_000),
    );
    let (output, receipt) = gate(
        dir.path(),
        &path,
        r#"(sleep 1; touch straggler) >/dev/null 2>&1 & printf '{"status":"PASS"}'"#,
    );
    assert_eq!(output.status.code(), Some(0), "{receipt}");
    std::thread::sleep(std::time::Duration::from_millis(1500));
    assert!(
        !dir.path().join("straggler").exists(),
        "a generator outlived its check"
    );
}

#[cfg(unix)]
#[test]
fn stdout_is_bounded_while_it_is_captured() {
    // At 0d7d714 a 64-byte limit retained all 131 106 bytes and printed a
    // 263 056-byte receipt before refusing.
    let dir = tempfile::tempdir().expect("tempdir");
    let text = contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 10_000)
        .replace(r#""max_stdout_bytes":65536"#, r#""max_stdout_bytes":64"#);
    let path = write(dir.path(), "c.json", &text);
    let script =
        r#"printf '{"status":"PASS","pad":"'; head -c 131072 /dev/zero | tr '\0' x; printf '"}'"#;
    let (output, receipt) = gate(dir.path(), &path, script);
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "CHECK_OUTPUT_REFUSED");
    assert!(receipt["reason"]
        .as_str()
        .is_some_and(|r| r.starts_with("RECEIPT_TOO_LARGE")));
    assert_eq!(receipt["verifier"]["stdout_bytes_seen"], 24 + 131_072 + 2);
    assert_eq!(
        receipt["verifier"]["stdout_hex"].as_str().map(str::len),
        Some(128)
    );
    assert!(
        output.stdout.len() < 4096,
        "receipt is {} bytes",
        output.stdout.len()
    );
}

#[cfg(windows)]
#[test]
fn a_timeout_ends_every_process_in_the_verifiers_tree() {
    // cmd starts ping, which inherits the pipes. At 0d7d714 only cmd was
    // killed, so the gate waited about 30 s for ping to close them.
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 500),
    );
    let started = std::time::Instant::now();
    let output = Command::new(GATE)
        .current_dir(dir.path())
        .args([
            "--contract",
            &path,
            "--",
            "cmd",
            "/C",
            "ping -n 30 127.0.0.1",
        ])
        .output()
        .expect("gate runs");
    assert!(started.elapsed() < std::time::Duration::from_secs(10));
    let receipt: Value = serde_json::from_slice(&output.stdout).expect("one JSON receipt");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
}

// Detached processes (Jeremy, 2026-11-13): a timeout is only a clock fact;
// losing a process the verifier started is reported as itself.

#[cfg(target_os = "linux")]
#[test]
fn a_process_that_left_the_group_is_still_killed_after_a_confirmed_check() {
    // setsid puts the worker in its own session, out of reach of killpg; the
    // gate, as subreaper, adopts it when its parent exits and kills it.
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 10_000),
    );
    let (output, receipt) = gate(
        dir.path(),
        &path,
        r#"(setsid sh -c 'sleep 1; touch escaped' >/dev/null 2>&1 &); printf '{"status":"PASS"}'"#,
    );
    assert_eq!(output.status.code(), Some(0), "{receipt}");
    assert_eq!(receipt["gate_outcome"], "CHECK_OUTPUT_CONFIRMED");
    // sh and its sleep: both had left the group, both are killed.
    assert_eq!(receipt["verifier"]["detached_processes_killed"], 2);
    std::thread::sleep(std::time::Duration::from_millis(1500));
    assert!(
        !dir.path().join("escaped").exists(),
        "a detached process outlived its check"
    );
}

#[cfg(target_os = "linux")]
#[test]
fn a_detached_process_holding_the_output_is_a_timeout_on_the_clock_and_is_killed() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 300),
    );
    let started = std::time::Instant::now();
    let (output, receipt) = gate(dir.path(), &path, "(setsid sleep 30 &); exit 0");
    assert!(
        started.elapsed() < std::time::Duration::from_secs(5),
        "{receipt}"
    );
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
    assert_eq!(receipt["verifier"]["timed_out"], true);
    assert_eq!(receipt["verifier"]["capture_complete"], true);
    assert_eq!(receipt["verifier"]["detached_processes_killed"], 1);
    assert!(receipt["verifier"]["elapsed_ms"]
        .as_u64()
        .is_some_and(|ms| ms >= 300));
    assert_eq!(receipt["verifier"]["deadline_ms"], 300);
}

#[cfg(target_os = "linux")]
#[test]
fn output_held_from_outside_the_gate_is_reported_as_an_escape_not_only_a_timeout() {
    // This test process, which the gate cannot reach, opens the verifier's
    // stdout pipe and keeps it open after the verifier exits.
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 1_000),
    );
    let child = Command::new(GATE)
        .current_dir(dir.path())
        .args([
            "--contract",
            &path,
            "--",
            "sh",
            "-c",
            "echo $$ > pid; sleep 0.5",
        ])
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("gate runs");
    let pid_file = dir.path().join("pid");
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(5);
    let pid = loop {
        if let Some(pid) = std::fs::read_to_string(&pid_file)
            .ok()
            .filter(|t| t.ends_with('\n'))
        {
            break pid.trim().to_owned();
        }
        assert!(
            std::time::Instant::now() < deadline,
            "verifier never started"
        );
        std::thread::sleep(std::time::Duration::from_millis(10));
    };
    let held = std::fs::OpenOptions::new()
        .write(true)
        .open(format!("/proc/{pid}/fd/1"))
        .expect("open the verifier's stdout pipe");
    let output = child.wait_with_output().expect("gate finishes");
    drop(held);
    let receipt: Value = serde_json::from_slice(&output.stdout).expect("one JSON receipt");
    assert_eq!(output.status.code(), Some(1));
    assert_eq!(receipt["gate_outcome"], "CONTAINMENT_ESCAPED", "{receipt}");
    assert_eq!(receipt["verifier"]["capture_complete"], false);
    assert_eq!(receipt["verifier"]["timed_out"], true);
}

// Re-review of #1635 at f46702be3 (Jeremy): a completion first seen after the
// deadline was accepted, because the loop checked "done" before the clock.

#[cfg(unix)]
#[test]
fn a_run_that_finishes_after_its_allowance_is_a_timeout_even_if_seen_at_once() {
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 1),
    );
    for _ in 0..5 {
        let (output, receipt) = gate(
            dir.path(),
            &path,
            r#"sleep 0.01; printf '{"status":"PASS"}'"#,
        );
        assert_eq!(output.status.code(), Some(1), "{receipt}");
        assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
        assert!(receipt["verifier"]["elapsed_ms"]
            .as_u64()
            .is_some_and(|ms| ms >= 10));
    }
}

#[cfg(unix)]
#[test]
fn a_gate_stalled_past_the_deadline_cannot_accept_the_late_run() {
    // The verifier prints PASS and closes its output at once, then exits at
    // 250 ms, past its 200 ms allowance. The gate is stopped after its readers
    // saw EOF and resumed after the exit; at f46702be3 it then saw "exited and
    // closed" before it looked at the clock, and confirmed.
    let dir = tempfile::tempdir().expect("tempdir");
    let path = write(
        dir.path(),
        "c.json",
        &contract(r#"[{"pointer":"/status","equals":"PASS"}]"#, 200),
    );
    let child = Command::new(GATE)
        .current_dir(dir.path())
        .args([
            "--contract",
            &path,
            "--",
            "sh",
            "-c",
            r#"printf '{"status":"PASS"}'; exec >&- 2>&-; sleep 0.25"#,
        ])
        .stdout(std::process::Stdio::piped())
        .spawn()
        .expect("gate runs");
    let pid = child.id().to_string();
    std::thread::sleep(std::time::Duration::from_millis(100));
    let stop = Command::new("kill")
        .args(["-STOP", &pid])
        .status()
        .expect("kill -STOP");
    assert!(stop.success());
    std::thread::sleep(std::time::Duration::from_millis(500));
    let resume = Command::new("kill")
        .args(["-CONT", &pid])
        .status()
        .expect("kill -CONT");
    assert!(resume.success());
    let output = child.wait_with_output().expect("gate finishes");
    let receipt: Value = serde_json::from_slice(&output.stdout).expect("one JSON receipt");
    assert_eq!(output.status.code(), Some(1), "{receipt}");
    assert_eq!(receipt["gate_outcome"], "VERIFIER_TIMEOUT");
    assert_eq!(receipt["verifier"]["timed_out"], true);
}
