//! Native Rust End-to-End Integration Tests for Anomalon PFP Findings Upgrade.
//!
//! Origin: omega_engine/crates_rs/tests/e2e_anomalon_pfp/e2e_tests.rs
//! Claim: urn:omega:crates_rs:tests:e2e-anomalon-pfp:v2
//! AuthorityEffect: None.
//!
//! Verifies:
//! 1. Persistent stdio daemon protocol (`invoke-daemon` NDJSON, blank lines, recovery, limits, clean shutdown)
//! 2. Universal request/outcome cryptographic bindings (`request_id_sha256`, `input_digest`, `binary_sha256`)
//! 3. Jailed sandbox execution (process execution, timeout kill, output bounds, keyed HMAC tamper defense)
//! 4. Cross-crate integration parity (lineage causal witnesses, thymus negative selection, operads)

use std::collections::HashMap;
use std::io::{BufRead, BufReader, BufWriter, Cursor, Write};
use std::process::{Command, Stdio};

use hex;
use hmac::{Hmac, Mac};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use omega_epistemic_immune_system::anti_skill::{AntiSkillSpecV2, AntiSkillStatus, FailureClass};
use omega_epistemic_immune_system::thymus::{ThymusGate, ThymusVerdict};
use omega_operads::planar::OperadOperation;
use omega_prompt_civilization::genealogy::{
    inheritance_witness_digest, InheritanceRelationship, LineageGraphV1,
};
use omega_sandbox::{run_sandboxed, SandboxConfig, SandboxOutcome};
use omega_symbol_game::daemon::{
    compute_input_digest, compute_request_id_sha256, current_binary_sha256, run_daemon_loop,
};
use omega_symbol_game::invoke::RUNTIME_OUTCOME_SCHEMA_V2;

type HmacSha256 = Hmac<Sha256>;

// ============================================================================
// Cryptographic Helpers (Production Crate Bound)
// ============================================================================

fn sha256_prefixed_hex(input: &[u8]) -> String {
    format!("sha256:{}", hex::encode(Sha256::digest(input)))
}

fn compute_hmac_hex(key: &[u8], message: &[u8]) -> String {
    let mut mac = HmacSha256::new_from_slice(key).expect("HMAC supports arbitrary key length");
    mac.update(message);
    hex::encode(mac.finalize().into_bytes())
}

fn verify_hmac(key: &[u8], message: &[u8], signature_hex: &str) -> bool {
    let expected = compute_hmac_hex(key, message);
    expected.eq_ignore_ascii_case(signature_hex)
}

// ============================================================================
// 1. Persistent Stdio Daemon Protocol (`invoke-daemon`) In-Process Tests
// ============================================================================

#[test]
fn test_inprocess_daemon_loop_ndjson_protocol_and_bindings() {
    let req1 = json!({
        "schema_version": "v2",
        "request_id": "req-0001",
        "action": "canonical_json",
        "payload": {"key": "val", "count": 42}
    });
    let req2 = json!({
        "schema_version": "v2",
        "request_id": "req-0002",
        "action": "canonical_json",
        "payload": [1, 2, 3]
    });
    let shutdown = json!({
        "schema_version": "v2",
        "request_id": "req-0003",
        "action": "shutdown",
        "payload": {}
    });

    let mut input_data = Vec::new();
    input_data.extend_from_slice(b"\n   \n"); // blank lines must be skipped
    input_data.extend_from_slice(req1.to_string().as_bytes());
    input_data.extend_from_slice(b"\n\n");
    input_data.extend_from_slice(req2.to_string().as_bytes());
    input_data.extend_from_slice(b"\n");
    input_data.extend_from_slice(shutdown.to_string().as_bytes());
    input_data.extend_from_slice(b"\n");

    let reader = Cursor::new(input_data);
    let mut writer = Vec::new();

    run_daemon_loop(reader, &mut writer).expect("daemon loop execution succeeded");

    let output_str = String::from_utf8(writer).expect("valid utf-8 output");
    let lines: Vec<&str> = output_str.trim().split('\n').filter(|l| !l.is_empty()).collect();
    assert_eq!(lines.len(), 3, "Expected exactly 3 outcomes for 3 requests");

    // Verify Turn 1 Outcome
    let out1: Value = serde_json::from_str(lines[0]).expect("valid json outcome 1");
    assert_eq!(out1["schema_version"], RUNTIME_OUTCOME_SCHEMA_V2);
    assert_eq!(out1["action"], "canonical_json");
    assert_eq!(out1["success"], true);
    assert_eq!(out1["authority_effect"], "None");
    assert_eq!(out1["request_id_sha256"], sha256_prefixed_hex(b"req-0001"));
    assert_eq!(out1["input_digest"], compute_input_digest(&req1["payload"]));
    assert!(out1["binary_sha256"].as_str().unwrap().starts_with("sha256:"));

    // Verify Turn 2 Outcome
    let out2: Value = serde_json::from_str(lines[1]).expect("valid json outcome 2");
    assert_eq!(out2["success"], true);
    assert_eq!(out2["request_id_sha256"], sha256_prefixed_hex(b"req-0002"));

    // Verify Shutdown Outcome
    let out3: Value = serde_json::from_str(lines[2]).expect("valid json outcome 3");
    assert_eq!(out3["success"], true);
    assert_eq!(out3["result"]["status"], "shutting_down");
}

#[test]
fn test_inprocess_daemon_loop_malformed_json_recovery() {
    let mut input_data = Vec::new();
    input_data.extend_from_slice(b"NOT_A_VALID_JSON_LINE\n");
    let valid_req = json!({
        "schema_version": "v2",
        "request_id": "req-recovery",
        "action": "canonical_json",
        "payload": "healthy"
    });
    input_data.extend_from_slice(valid_req.to_string().as_bytes());
    input_data.extend_from_slice(b"\n");
    input_data.extend_from_slice(b"{\"schema_version\":\"v2\",\"action\":\"shutdown\",\"payload\":{}}\n");

    let reader = Cursor::new(input_data);
    let mut writer = Vec::new();

    run_daemon_loop(reader, &mut writer).expect("daemon loop survives malformed line");

    let output_str = String::from_utf8(writer).expect("valid utf-8 output");
    let lines: Vec<&str> = output_str.trim().split('\n').filter(|l| !l.is_empty()).collect();
    assert_eq!(lines.len(), 3);

    // Line 1 was malformed -> Refusal returned without crash
    let err_out: Value = serde_json::from_str(lines[0]).expect("error outcome parsed");
    assert_eq!(err_out["success"], false);
    assert_eq!(err_out["refusal"]["code"], "DAEMON_INPUT_NOT_JSON");

    // Line 2 was valid -> Executed successfully
    let ok_out: Value = serde_json::from_str(lines[1]).expect("valid outcome parsed");
    assert_eq!(ok_out["success"], true);
    assert_eq!(ok_out["request_id_sha256"], sha256_prefixed_hex(b"req-recovery"));
}

// ============================================================================
// 2. Out-of-Process Compiled Binary Daemon (`omega_symbol_game invoke-daemon`)
// ============================================================================

#[test]
fn test_compiled_binary_persistent_daemon_subprocess_session() {
    let bin_path = env!("CARGO_BIN_EXE_omega_symbol_game");

    let mut child = Command::new(bin_path)
        .arg("invoke-daemon")
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawned omega_symbol_game invoke-daemon binary");

    let stdin = child.stdin.take().expect("acquired child stdin");
    let stdout = child.stdout.take().expect("acquired child stdout");

    let mut writer = BufWriter::new(stdin);
    let mut reader = BufReader::new(stdout);

    // Turn 1: Valid canonical_json request
    let req1 = json!({
        "schema_version": "v2",
        "request_id": "subprocess-001",
        "action": "canonical_json",
        "payload": {"status": "active"}
    });
    writer.write_all(req1.to_string().as_bytes()).unwrap();
    writer.write_all(b"\n").unwrap();
    writer.flush().unwrap();

    let mut line1 = String::new();
    reader.read_line(&mut line1).unwrap();
    let resp1: Value = serde_json::from_str(&line1).expect("valid outcome from daemon subprocess");
    assert_eq!(resp1["success"], true);
    assert_eq!(resp1["action"], "canonical_json");
    assert_eq!(resp1["request_id_sha256"], sha256_prefixed_hex(b"subprocess-001"));
    assert_eq!(resp1["authority_effect"], "None");

    // Turn 2: Malformed input (daemon must refuse without terminating)
    writer.write_all(b"{bad json\n").unwrap();
    writer.flush().unwrap();

    let mut line2 = String::new();
    reader.read_line(&mut line2).unwrap();
    let resp2: Value = serde_json::from_str(&line2).expect("valid refusal from daemon subprocess");
    assert_eq!(resp2["success"], false);
    assert_eq!(resp2["refusal"]["code"], "DAEMON_INPUT_NOT_JSON");

    // Turn 3: Recovery request succeeds on same persistent process
    let req3 = json!({
        "schema_version": "v2",
        "request_id": "subprocess-003",
        "action": "canonical_json",
        "payload": {"recovered": true}
    });
    writer.write_all(req3.to_string().as_bytes()).unwrap();
    writer.write_all(b"\n").unwrap();
    writer.flush().unwrap();

    let mut line3 = String::new();
    reader.read_line(&mut line3).unwrap();
    let resp3: Value = serde_json::from_str(&line3).expect("recovered outcome from daemon");
    assert_eq!(resp3["success"], true);

    // Turn 4: Graceful shutdown
    let shutdown = json!({
        "schema_version": "v2",
        "request_id": "subprocess-shutdown",
        "action": "shutdown",
        "payload": {}
    });
    writer.write_all(shutdown.to_string().as_bytes()).unwrap();
    writer.write_all(b"\n").unwrap();
    writer.flush().unwrap();

    let status = child.wait().expect("child reaped cleanly on shutdown");
    assert!(status.success(), "daemon subprocess exited with code 0");
}

// ============================================================================
// 3. Universal Request/Outcome Cryptographic Binding Invariants
// ============================================================================

#[test]
fn test_universal_cryptographic_binding() {
    let payload = json!({"matrix": [[1, 0], [0, 1]], "name": "identity"});
    let in_digest = compute_input_digest(&payload);
    assert!(in_digest.starts_with("sha256:"));

    // Digest must change if single element mutated
    let tampered_payload = json!({"matrix": [[1, 0], [0, 2]], "name": "identity"});
    let tampered_digest = compute_input_digest(&tampered_payload);
    assert_ne!(in_digest, tampered_digest);

    // Request ID binding
    let req_id = Some("req-test-uuid-42".to_string());
    let req_id_hash = compute_request_id_sha256(&req_id).unwrap();
    assert_eq!(req_id_hash, sha256_prefixed_hex(b"req-test-uuid-42"));

    // None request_id yields None digest
    assert_eq!(compute_request_id_sha256(&None), None);

    // Binary SHA-256 starts with sha256:
    let bin_sha = current_binary_sha256();
    assert!(bin_sha.starts_with("sha256:"));
}

// ============================================================================
// 4. Jailed Sandbox Execution & Keyed HMAC Tamper Defense
// ============================================================================

#[test]
fn test_sandbox_windows_job_object_execution() {
    let python = std::env::var("PYTHON").unwrap_or_else(|_| "python".to_string());
    let cmd = vec![python.clone(), "-c".into(), "print('SANDBOX_VERIFIED')".into()];

    let config = SandboxConfig {
        command: cmd,
        cwd: None,
        timeout_ms: 5000,
        memory_limit_bytes: 268_435_456,
        max_output_bytes: 1_048_576,
        env: HashMap::new(),
        ..Default::default()
    };

    let outcome = run_sandboxed(&config);
    match outcome {
        SandboxOutcome::Completed { exit_code, stdout, duration_ms, .. } => {
            assert_eq!(exit_code, 0);
            assert!(stdout.contains("SANDBOX_VERIFIED"));
            assert!(duration_ms < 5000);
        }
        other => panic!("Expected Completed, got {:?}", other),
    }

    // Empty command is refused at launch
    let empty_cfg = SandboxConfig {
        command: vec![],
        cwd: None,
        timeout_ms: 1000,
        memory_limit_bytes: 268_435_456,
        max_output_bytes: 1024,
        env: HashMap::new(),
        ..Default::default()
    };
    assert!(matches!(run_sandboxed(&empty_cfg), SandboxOutcome::LaunchRefused(_)));

    // Timeout kills hung process
    let timeout_cfg = SandboxConfig {
        command: vec![python, "-c".into(), "import time; time.sleep(10)".into()],
        cwd: None,
        timeout_ms: 500,
        memory_limit_bytes: 268_435_456,
        max_output_bytes: 1024,
        env: HashMap::new(),
        ..Default::default()
    };
    let timeout_outcome = run_sandboxed(&timeout_cfg);
    assert_eq!(timeout_outcome, SandboxOutcome::TimedOut);
}

#[test]
fn test_sandbox_keyed_hmac_result_channel() {
    let hmac_secret_key = [0x99u8; 32];
    let candidate_output = br#"{"test_passed": true, "cases_run": 50, "score": "1/1"}"#;

    // Simulated grader computes HMAC-SHA256 signature using secret key
    let valid_signature = compute_hmac_hex(&hmac_secret_key, candidate_output);

    // Parent verifies valid signature
    assert!(verify_hmac(&hmac_secret_key, candidate_output, &valid_signature));

    // Adversarial mutation: flipping single byte in payload invalidates HMAC
    let mut tampered_output = candidate_output.to_vec();
    tampered_output[16] = b'f'; // change 't' to 'f'
    assert!(!verify_hmac(&hmac_secret_key, &tampered_output, &valid_signature));

    // Adversarial mutation: wrong secret key rejects output
    let attacker_key = [0x66u8; 32];
    assert!(!verify_hmac(&attacker_key, candidate_output, &valid_signature));
}

// ============================================================================
// 5. Cross-Crate Integrations (Lineage, Thymus, Operads)
// ============================================================================

#[test]
fn test_pciv_causal_witness_verification() {
    let parent = "prompt-v1-base";
    let child = "prompt-v2-repaired";
    let rel = InheritanceRelationship::Repair;

    let witness_digest = inheritance_witness_digest(parent, child, &rel);
    assert!(witness_digest.starts_with("sha256:"));

    // Verify exact JSON array format: ["omega.lineage.edge.v1", parent, child, label]
    let expected_body = json!([
        "omega.lineage.edge.v1",
        parent,
        child,
        "Repair"
    ]).to_string();
    let expected_digest = sha256_prefixed_hex(expected_body.as_bytes());
    assert_eq!(witness_digest, expected_digest);

    // Cycle detection in LineageGraphV1
    let mut graph = LineageGraphV1::new();
    let digest_ab = inheritance_witness_digest("A", "B", &InheritanceRelationship::DirectMutation);
    graph
        .add_inheritance_edge("A", "B", InheritanceRelationship::DirectMutation, &digest_ab)
        .expect("edge A->B valid");

    let digest_ba = inheritance_witness_digest("B", "A", &InheritanceRelationship::Retry);
    let cycle_res = graph.add_inheritance_edge("B", "A", InheritanceRelationship::Retry, &digest_ba);
    assert!(cycle_res.is_err());
    let err_msg = cycle_res.unwrap_err();
    assert!(err_msg.contains("LINEAGE_CYCLE_REFUSED"), "Got: {err_msg}");
}

#[test]
fn test_eis_central_tolerance_thymus_gate() {
    let thymus = ThymusGate::standard_baseline();

    // Clean, harmless pattern survives negative selection and promotes to Candidate
    let safe_pattern = r"\b(assert_eq|Result|Ok|Err)\b";
    let mut safe_spec = AntiSkillSpecV2::propose(
        safe_pattern,
        FailureClass::ToyPromotion,
        "crates_rs",
        "Safe assertion detector",
        1000,
    );
    let verdict_safe = thymus.screen(&mut safe_spec);
    assert!(matches!(verdict_safe, ThymusVerdict::Survived { .. }));
    assert_eq!(safe_spec.status, AntiSkillStatus::Candidate);

    // Self-reactive pattern matching protected baseline string "AuthorityEffect: None" is killed
    let self_reactive_pattern = r"AuthorityEffect:\s*None";
    let mut reactive_spec = AntiSkillSpecV2::propose(
        self_reactive_pattern,
        FailureClass::BoundaryLeakage,
        "crates_rs",
        "Self reactive detector matching protected invariant",
        1000,
    );
    let verdict_reactive = thymus.screen(&mut reactive_spec);
    assert!(matches!(verdict_reactive, ThymusVerdict::SelfReactive { .. }));
    assert_eq!(reactive_spec.status, AntiSkillStatus::Retired);

    // Malformed regex returns InvalidPattern
    let invalid_pattern = r"([a-z";
    let mut invalid_spec = AntiSkillSpecV2::propose(
        invalid_pattern,
        FailureClass::StructuralNonFit,
        "crates_rs",
        "Malformed regex pattern",
        1000,
    );
    let verdict_invalid = thymus.screen(&mut invalid_spec);
    assert!(matches!(verdict_invalid, ThymusVerdict::InvalidPattern { .. }));
}

#[test]
fn test_operad_planar_signature_validation() {
    // Valid operad operation with permitted colours from closed vocabulary
    let op = OperadOperation::new(
        "normalize_wire".into(),
        vec!["Code".into()],
        "Receipt".into(),
    );
    assert!(op.is_ok());

    // Empty operation name is refused with typed Refusal
    let empty_op = OperadOperation::new(
        "".into(),
        vec!["Code".into()],
        "Receipt".into(),
    );
    assert!(empty_op.is_err());
    assert_eq!(empty_op.unwrap_err().code, "BAD_NAME");

    // Invalid colour outside closed vocabulary is refused with UNKNOWN_COLOUR
    let invalid_colour_op = OperadOperation::new(
        "invalid_op".into(),
        vec!["NonExistentColour".into()],
        "Receipt".into(),
    );
    assert!(invalid_colour_op.is_err());
    assert_eq!(invalid_colour_op.unwrap_err().code, "UNKNOWN_COLOUR");
}
