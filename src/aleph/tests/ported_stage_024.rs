//! Ported Stage 024 pullback monic factorization tests.
//!
//! `AuthorityEffect: None`.

use aleph::stage024::Stage024Candidate;
use aleph::wire::{self, RequestEnvelope};
use aleph::AlephError;
use serde_json::json;

#[test]
fn test_valid_stage_024_pullback_receipt() {
    let candidate = Stage024Candidate::new(
        vec!["s0", "s1"],
        vec!["x0", "x1", "x2"],
        vec![("s0", "x0"), ("s1", "x1")],
        vec!["true", "false"],
        "true",
        vec![("x0", "true"), ("x1", "true"), ("x2", "false")],
    );

    let receipt = candidate.verify().expect("Valid candidate must PASS");
    assert_eq!(receipt.stage, 24);
    assert_eq!(receipt.status, "PASS");
    assert!(receipt.monic_certified);
    assert!(receipt.commutativity_certified);
    assert!(receipt.pullback_certified);
    assert_eq!(receipt.subobject_size, 2);
    assert_eq!(receipt.ambient_size, 3);
}

#[test]
fn test_fail_closed_non_monic_defect() {
    let candidate = Stage024Candidate::new(
        vec!["s0", "s1"],
        vec!["x0", "x1"],
        vec![("s0", "x0"), ("s1", "x0")],
        vec!["true", "false"],
        "true",
        vec![("x0", "true"), ("x1", "false")],
    );

    let err = candidate.verify().unwrap_err();
    match err {
        AlephError::DomainDefect { code, detail } => {
            assert_eq!(code, "ERR_SUBOBJECT_MONO_DEFECT");
            assert!(detail.contains("fibers collide"));
        }
        other => panic!("Expected ERR_SUBOBJECT_MONO_DEFECT, got {other:?}"),
    }
}

#[test]
fn test_fail_closed_label_mismatch_non_commuting() {
    let candidate = Stage024Candidate::new(
        vec!["s0", "s1"],
        vec!["x0", "x1"],
        vec![("s0", "x0"), ("s1", "x1")],
        vec!["true", "false"],
        "true",
        vec![("x0", "true"), ("x1", "false")],
    );

    let err = candidate.verify().unwrap_err();
    match err {
        AlephError::DomainDefect { code, detail } => {
            assert_eq!(code, "R024_LABEL_MISMATCH");
            assert!(detail.contains("Diagram does not commute"));
        }
        other => panic!("Expected R024_LABEL_MISMATCH, got {other:?}"),
    }
}

#[test]
fn test_fail_closed_not_pullback_defect() {
    let candidate = Stage024Candidate::new(
        vec!["s0"],
        vec!["x0", "x2"],
        vec![("s0", "x0")],
        vec!["true", "false"],
        "true",
        vec![("x0", "true"), ("x2", "true")],
    );

    let err = candidate.verify().unwrap_err();
    match err {
        AlephError::DomainDefect { code, detail } => {
            assert_eq!(code, "R024_NOT_PULLBACK");
            assert!(detail.contains("not in the image of m"));
        }
        other => panic!("Expected R024_NOT_PULLBACK, got {other:?}"),
    }
}

#[test]
fn test_boundary_packet_round_trip_parse_and_verify() {
    let packet = "<stage024<sub<s0><s1>><amb<x0><x1><x2>><m<<s0><x0>><<s1><x1>>><truth<true><false>><true<true>><chi<<x0><true>><<x1><true>><<x2><false>>>>";
    let candidate =
        Stage024Candidate::parse_boundary_packet(packet).expect("Valid packet must parse");
    let receipt = candidate.verify().expect("Parsed packet must verify");
    assert_eq!(receipt.status, "PASS");
    assert_eq!(receipt.ambient_size, 3);
    assert_eq!(receipt.subobject_size, 2);
}

#[test]
fn test_integration_valid_boundary_packet_and_wire_op() {
    let packet = "<stage024<sub<s0><s1>><amb<x0><x1><x2>><m<<s0><x0>><<s1><x1>>><truth<true><false>><true<true>><chi<<x0><true>><<x1><true>><<x2><false>>>>";
    let candidate = Stage024Candidate::parse_boundary_packet(packet)
        .expect("Valid pure boundary packet should parse without error");

    let receipt = candidate
        .verify()
        .expect("Valid pullback monic square should verify PASS");
    let json_str = serde_json::to_string(&receipt).expect("Receipt must serialize to JSON");
    assert!(json_str.contains("\"status\":\"PASS\""));
    assert!(json_str.contains("\"stage\":24"));

    let resp = wire::handle_request(&RequestEnvelope {
        id: "s024-1".to_string(),
        op: "stage024".to_string(),
        payload: json!({ "packet": packet }),
    });
    assert!(resp.ok);
    assert_eq!(resp.result["status"], json!("PASS"));
}

#[test]
fn test_integration_non_monic_fiber_collision_fails_closed() {
    let packet = "<stage024<sub<s0><s1>><amb<x0><x1>><m<<s0><x0>><<s1><x0>>><truth<true><false>><true<true>><chi<<x0><true>><<x1><false>>>>";
    let candidate = Stage024Candidate::parse_boundary_packet(packet)
        .expect("Syntax is valid even if mathematical structure fails");

    let err = candidate
        .verify()
        .expect_err("Non-monic map must fail verification");
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "ERR_SUBOBJECT_MONO_DEFECT" && detail.contains("fibers collide")
    ));
}

#[test]
fn test_integration_label_mismatch_fails_closed() {
    let packet = "<stage024<sub<s0><s1>><amb<x0><x1>><m<<s0><x0>><<s1><x1>>><truth<true><false>><true<true>><chi<<x0><true>><<x1><false>>>>";
    let candidate =
        Stage024Candidate::parse_boundary_packet(packet).expect("Packet syntax is valid");

    let err = candidate
        .verify()
        .expect_err("Non-commuting square must fail verification");
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "R024_LABEL_MISMATCH" && detail.contains("Diagram does not commute")
    ));
}

#[test]
fn test_integration_not_pullback_fails_closed() {
    let packet = "<stage024<sub<s0>><amb<x0><x2>><m<<s0><x0>>><truth<true><false>><true<true>><chi<<x0><true>><<x2><true>>>>";
    let candidate =
        Stage024Candidate::parse_boundary_packet(packet).expect("Packet syntax is valid");

    let err = candidate
        .verify()
        .expect_err("Non-pullback must fail verification");
    assert!(matches!(
        err,
        AlephError::DomainDefect { ref code, ref detail }
        if code == "R024_NOT_PULLBACK" && detail.contains("not in the image of m")
    ));
}

#[test]
fn test_integration_malformed_syntax_fails_closed() {
    let unclosed = "<stage024<sub<s0><s1>>";
    let err = Stage024Candidate::parse_boundary_packet(unclosed)
        .expect_err("Unclosed packet must fail");
    assert!(matches!(err, AlephError::MalformedInput(_)));

    let missing_section = "<stage024<sub<s0><s1>><amb<x0><x1>>>";
    let err = Stage024Candidate::parse_boundary_packet(missing_section)
        .expect_err("Missing sections must fail");
    assert!(matches!(err, AlephError::MalformedInput(ref msg) if msg.contains("Missing")));
}
