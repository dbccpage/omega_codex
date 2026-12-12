//! Ported v001 binary falsifiers, run against `--compat v001`.
//! The four falsifiers and one positive control, through the binary.

use serde_json::{json, Value};
use std::io::Write;
use std::process::{Command, Stdio};

fn run(cmd: &str, body: Value) -> (i32, Value) {
    run_raw(&serde_json::json!({"cmd": cmd, "body": body}).to_string())
}

fn run_raw(input: &str) -> (i32, Value) {
    let bin = env!("CARGO_BIN_EXE_woland_v013");
    let mut child = Command::new(bin)
        .args(["--compat", "v001"])
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn woland_v013");
    child
        .stdin
        .as_mut()
        .unwrap()
        .write_all(input.as_bytes())
        .unwrap();
    let output = child.wait_with_output().unwrap();
    let text = String::from_utf8(output.stdout).unwrap();
    let parsed: Value = serde_json::from_str(text.trim()).unwrap_or_else(|_| {
        panic!("stdout was not JSON: {text:?} stderr={}", String::from_utf8_lossy(&output.stderr))
    });
    (output.status.code().unwrap_or(1), parsed)
}

fn construct() -> Value {
    json!({
        "seat": "Construct",
        "colour": "Claim",
        "trace_id": "tr-construct",
        "candidate_text": "candidate",
        "route_or_gap": "gap",
        "breaks_d4": "d4 note",
        "breaks_d5": "d5 note",
        "projection_only": false,
        "moment_only": false,
        "welch_k": "unset",
        "claim_bound": "no common unbiased ray for an exact triple"
    })
}

fn receipt_body(cost: Value) -> Value {
    json!({
        "status": "sealed",
        "command": "woland_v001 dry-run",
        "git_rev": "abc",
        "input_sha256": "ab".repeat(32),
        "models": {"requested": [], "returned": []},
        "calls": 0,
        "cost_usd": cost,
        "operads_found": 1,
        "antibodies_kept": 0,
        "antibodies_dropped": 0,
        "authority_effect": "None",
        "authorized_by": null
    })
}

#[test]
fn refuses_undeclared_colour() {
    let mut response = construct();
    response["colour"] = json!("Contract");
    let (code, body) = run("validate", response);
    assert_eq!(code, 1);
    assert_eq!(body["ok"], false);
    assert!(body["error"].as_str().unwrap().contains("undeclared colour"));
}

#[test]
fn refuses_float_in_hashed_field() {
    let (code, body) = run("canon", json!({"mass": 0.0}));
    assert_eq!(code, 1);
    assert_eq!(body["ok"], false);
    assert_eq!(body["error"], "float in hashed field");
}

#[test]
fn refuses_negative_zero_as_a_float_in_hashed_fields() {
    let (code, body) = run_raw(r#"{"cmd":"canon","body":{"n":-0}}"#);
    assert_eq!(code, 1);
    assert_eq!(body, json!({"ok":false,"error":"float in hashed field"}));
}

#[test]
fn rejects_out_of_range_numbers_during_intake() {
    let (code, body) = run_raw("{\"cmd\":\"canon\",\"body\":\n[1e400]}");
    assert_eq!(code, 1);
    assert_eq!(
        body,
        json!({"ok":false,"error":"stdin is not JSON: number out of range at line 2 column 6"})
    );
}

#[test]
fn drops_antibody_that_matches_its_benign_control() {
    let (code, body) = run(
        "screen",
        json!({
            "antibodies": [{
                "trigger": {"kind": "regex", "pattern": "UNIQUE_BENIGN_TOKEN"},
                "failing_witness": {"trace_id": "tr-fail", "excerpt": "saw the token"},
                "benign_control": {"note": "UNIQUE_BENIGN_TOKEN"},
                "status": "CANDIDATE",
                "drop_reason": null
            }],
            "clean_panel": [{"note": "clean-a"}, {"note": "clean-b"}, {"note": "clean-c"}]
        }),
    );
    assert_eq!(code, 0, "{body}");
    assert_eq!(body["ok"], true);
    let row = &body["antibodies"][0];
    assert_eq!(row["status"], "CANDIDATE");
    assert_eq!(row["drop_reason"], "matched benign_control");
    assert!(row["antibody_id"].as_str().unwrap().starts_with("ab_"));
}

#[test]
fn refuses_nonzero_and_float_cost() {
    let (code, body) = run("receipt", receipt_body(json!(1)));
    assert_eq!(code, 1);
    assert_eq!(body["error"], "cost_usd must be integer 0");
    let (code, body) = run("receipt", receipt_body(json!(0.0)));
    assert_eq!(code, 1);
    assert_eq!(body["error"], "float in hashed field");
}

#[test]
fn positive_control_construct_and_two_step_operad() {
    let (code, body) = run("validate", construct());
    assert_eq!(code, 0, "{body}");
    assert_eq!(body["valid"], true);
    let (code, mined) = run(
        "mine-operads",
        json!({
            "traces": [{
                "stage_sequence": ["PROPOSE", "CHECK"],
                "input_colours": ["Claim", "Counterexample"],
                "output_colour": "Audit",
                "arity": 2,
                "trace_id": "tr-check",
                "check_passed": true
            }]
        }),
    );
    assert_eq!(code, 0, "{mined}");
    assert_eq!(mined["operads"].as_array().unwrap().len(), 1);
    let row = &mined["operads"][0];
    assert_eq!(row["arity"], 2);
    assert_eq!(row["outcome_count"], 1);
    assert_eq!(row["trace_ids"][0], "tr-check");
    assert!(row["operad_id"].as_str().unwrap().starts_with("op_"));

    let (code, sealed) = run("receipt", receipt_body(json!(0)));
    assert_eq!(code, 0, "{sealed}");
    assert_eq!(sealed["receipt"]["cost_usd"], 0);
    assert_eq!(sealed["receipt"]["authority_effect"], "None");
    assert!(sealed["receipt"]["authorized_by"].is_null());
    let (canon_code, canon) = run("canon", sealed["receipt"].clone());
    assert_eq!(canon_code, 0);
    assert_eq!(canon["sha256"], sealed["sha256"]);
}
