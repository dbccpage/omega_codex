//! Rust PR-audit REFUTE/VERIFY decisions against frozen Python goldens. AuthorityEffect: None.
//!
//! The fixture was written by running the retired Python
//! `cicd_process_flow` control_replay / verification code on each payload
//! before that code was deleted. Every decided value, digest and refusal code
//! must match; for VERIFY refusals the Python `ValueError` message must match
//! the Rust refusal message.

use omega_policy::pr_audit::{refute, verify};
use serde_json::Value;

fn goldens() -> Value {
    serde_json::from_str(include_str!(
        "fixtures/python_pr_audit_refute_verify_v1.json"
    ))
    .expect("golden fixture parses")
}

#[test]
fn refute_matches_python_for_every_golden_case() {
    let doc = goldens();
    let cases = doc["refute"].as_array().unwrap();
    assert!(cases.len() >= 20);
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let got = refute::assess_wire(&case["payload"]);
        let want = &case["python"];
        assert_eq!(got["status"], want["status"], "{name}");
        if want["status"] == "REFUSED" {
            assert_eq!(got["code"], want["code"], "{name}");
        } else {
            assert_eq!(got["disposition"], want["disposition"], "{name}");
            assert_eq!(got["replays"], want["replays"], "{name}");
        }
        assert_eq!(got["authority_effect"], "None", "{name}");
    }
}

#[test]
fn verify_matches_python_for_every_golden_case() {
    let doc = goldens();
    let cases = doc["verify"].as_array().unwrap();
    assert!(cases.len() >= 25);
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let payload = &case["payload"];
        let got = match case["action"].as_str().unwrap() {
            "pr_audit_verify_assess" => verify::assess_wire_outcome(payload),
            "pr_audit_verify_preflight" => verify::preflight_wire_outcome(payload),
            "pr_audit_verify_gate" => verify::gate_wire_outcome(payload),
            other => panic!("unknown golden action {other}"),
        };
        let want = &case["python"];
        assert_eq!(got["status"], want["status"], "{name}: {got}");
        if want["status"] == "REFUSED" {
            assert_eq!(got["message"], want["python_message"], "{name}");
            assert!(
                got["code"].as_str().unwrap().starts_with("VERIFY_"),
                "{name}"
            );
        } else {
            assert_eq!(got["value"], want["value"], "{name}");
        }
    }
}
