use aleph::{
    auth,
    fence::AuthorityEffect,
    finite_models,
    minus_one::{self, Polarity, Port, Role},
    obstruction, refinement, relation,
    wire::{self, RequestEnvelope},
    AlephError,
};
use serde::{ser, Serialize};
use serde_json::{json, Value};

struct FailingSerialize;

impl Serialize for FailingSerialize {
    fn serialize<S>(&self, _serializer: S) -> Result<S::Ok, S::Error>
    where
        S: ser::Serializer,
    {
        Err(ser::Error::custom("intentional serialization failure"))
    }
}

#[test]
fn aleph_error_display_std_error_and_serde_roundtrip() {
    let cases = vec![
        (
            AlephError::MalformedInput("bad json".to_string()),
            "malformed_input",
            "bad json",
        ),
        (
            AlephError::DimensionMismatch {
                expected: 3,
                actual: 2,
                context: "test_ctx".to_string(),
            },
            "dimension_mismatch",
            "test_ctx",
        ),
        (
            AlephError::OutOfRange {
                field: "idx".to_string(),
                detail: "idx 5 >= 2".to_string(),
            },
            "out_of_range",
            "idx 5 >= 2",
        ),
        (
            AlephError::InvalidPartition("empty block".to_string()),
            "invalid_partition",
            "empty block",
        ),
        (
            AlephError::InvalidInvolution("not idempotent".to_string()),
            "invalid_involution",
            "not idempotent",
        ),
        (
            AlephError::InvalidGeometry("degenerate simplex".to_string()),
            "invalid_geometry",
            "degenerate simplex",
        ),
        (
            AlephError::DivisionByZero("denom=0".to_string()),
            "division_by_zero",
            "denom=0",
        ),
        (
            AlephError::ArithmeticOverflow("i64 overflow".to_string()),
            "arithmetic_overflow",
            "i64 overflow",
        ),
        (
            AlephError::SerializationFailed("cannot encode".to_string()),
            "serialization_failed",
            "cannot encode",
        ),
        (
            AlephError::InternalInvariant("impossible state".to_string()),
            "internal_invariant",
            "impossible state",
        ),
    ];

    for (err, expected_kind, expected_substr) in cases {
        let display = err.to_string();
        assert!(
            display.contains(expected_substr),
            "Display '{display}' missing '{expected_substr}'"
        );
        let dyn_err: &dyn std::error::Error = &err;
        assert_eq!(dyn_err.to_string(), display);

        let val = serde_json::to_value(&err).expect("serialize AlephError");
        assert_eq!(val["kind"], Value::String(expected_kind.to_string()));
        assert!(val.get("detail").is_some(), "missing detail field in {val}");

        let roundtrip: AlephError = serde_json::from_value(val).expect("deserialize AlephError");
        assert_eq!(roundtrip, err);
    }
}

#[test]
fn domain_functions_return_structured_aleph_errors() {
    assert!(matches!(
        auth::check_auth(&[0], &[true, false], None),
        Err(AlephError::DimensionMismatch {
            expected: 1,
            actual: 2,
            ..
        })
    ));
    assert!(matches!(
        finite_models::check_controls(Some(1), None, None, None, None, None),
        Err(AlephError::MalformedInput(_))
    ));
    assert!(matches!(
        minus_one::check_confrontation(
            &[Polarity::Hit],
            &[(
                Port {
                    tok: 0,
                    role: Role::Adm
                },
                Port {
                    tok: 4,
                    role: Role::Adm
                }
            )]
        ),
        Err(AlephError::OutOfRange { .. })
    ));
    assert!(matches!(
        obstruction::check_obstruction(&[1, 2], &[1]),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    assert!(matches!(
        obstruction::fin_decode(&[1], &[true, false], 1),
        Err(AlephError::DimensionMismatch {
            expected: 1,
            actual: 2,
            ..
        })
    ));
    assert!(matches!(
        refinement::check_joint(&[1], &[1, 2]),
        Err(AlephError::DimensionMismatch {
            expected: 1,
            actual: 2,
            ..
        })
    ));
    assert!(matches!(
        relation::check_wir(&[vec![false, true], vec![false]], None, None),
        Err(AlephError::DimensionMismatch {
            expected: 2,
            actual: 1,
            ..
        })
    ));
    assert!(matches!(
        relation::check_wir(&[vec![false]], Some(0), Some(3)),
        Err(AlephError::OutOfRange { .. })
    ));
    assert!(matches!(
        relation::check_wir(&[vec![false]], Some(0), None),
        Err(AlephError::MalformedInput(_))
    ));
}

#[test]
fn encode_result_propagates_serialization_failure_without_null() {
    let encoded = wire::encode_result(Ok(FailingSerialize));
    match encoded {
        Err(AlephError::SerializationFailed(detail)) => {
            assert!(
                detail.contains("intentional serialization failure"),
                "unexpected detail: {detail}"
            );
            let envelope = wire::envelope_from_outcome(
                "ser-fail-1",
                "obstruction_check",
                Err(AlephError::SerializationFailed(detail)),
            );
            assert!(!envelope.ok);
            assert_eq!(envelope.authority_effect, AuthorityEffect::None);
            assert_ne!(envelope.result, Value::Null);
            let err_str = envelope.result["error"]
                .as_str()
                .expect("error must be a JSON string");
            assert!(err_str.contains("intentional serialization failure"));

            let serialized = serde_json::to_value(&envelope).expect("envelope serializes");
            assert_eq!(serialized["ok"], Value::Bool(false));
            assert_eq!(serialized["authority_effect"], json!("none"));
            assert!(serialized["result"]["error"]
                .as_str()
                .is_some_and(|s| s.contains("intentional serialization failure")));
        }
        other => panic!("expected Err(SerializationFailed), got {other:?}"),
    }
}

#[test]
fn wire_error_shape_preserved_for_domain_and_json_errors() {
    let req = RequestEnvelope {
        id: "err-obs-1".to_string(),
        op: "obstruction_check".to_string(),
        payload: json!({ "pi": [1, 2], "need": [1] }),
    };
    let resp = wire::handle_request(&req);
    assert!(!resp.ok);
    assert_eq!(resp.id, "err-obs-1");
    assert_eq!(resp.op, "obstruction_check");
    assert_eq!(resp.authority_effect, AuthorityEffect::None);
    assert_ne!(resp.result, Value::Null);
    assert!(resp.result["error"]
        .as_str()
        .is_some_and(|s| s.contains("dimension mismatch")));

    let malformed = wire::handle_jsonl_line("{not-json");
    assert!(matches!(malformed, Err(AlephError::MalformedInput(_))));
}

#[test]
fn aleph_check_binary_emits_error_envelope_on_malformed_jsonl() {
    use std::io::Write;
    use std::process::{Command, Stdio};

    let bin = env!("CARGO_BIN_EXE_aleph-check");
    let input = concat!(
        "{not-valid-json\n",
        "{\"id\":\"unknown-1\",\"op\":\"no_such_op\",\"payload\":{}}\n",
        "{\"id\":\"bad-obs-1\",\"op\":\"obstruction_check\",\"payload\":{\"pi\":[1,2],\"need\":[1]}}\n",
        "{\"id\":\"ok-1\",\"op\":\"words_norm\",\"payload\":{\"ops\":[\"down\",\"up\"]}}\n"
    );

    let mut child = Command::new(bin)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("spawn aleph-check");
    let mut stdin = child.stdin.take().expect("stdin");
    let writer = std::thread::spawn(move || {
        let _ = stdin.write_all(input.as_bytes());
        let _ = stdin.flush();
    });
    let output = child.wait_with_output().expect("wait aleph-check");
    writer.join().expect("stdin writer");

    assert!(
        output.status.success(),
        "aleph-check exited non-zero ({:?}): stderr={}",
        output.status.code(),
        String::from_utf8_lossy(&output.stderr)
    );

    let stdout = String::from_utf8(output.stdout).expect("utf8 stdout");
    let lines: Vec<Value> = stdout
        .lines()
        .map(str::trim)
        .filter(|l| !l.is_empty())
        .map(|l| serde_json::from_str::<Value>(l).expect("valid JSON output line"))
        .collect();
    assert_eq!(lines.len(), 4, "expected 4 response lines, got {lines:?}");

    // 1. Malformed JSON line
    assert_eq!(lines[0]["ok"], Value::Bool(false));
    assert_eq!(lines[0]["authority_effect"], json!("none"));
    assert_ne!(lines[0]["result"], Value::Null);
    assert!(lines[0]["result"]["error"]
        .as_str()
        .is_some_and(|s| !s.is_empty()));

    // 2. Unknown op
    assert_eq!(lines[1]["id"], json!("unknown-1"));
    assert_eq!(lines[1]["ok"], Value::Bool(false));
    assert_eq!(lines[1]["authority_effect"], json!("none"));
    assert!(lines[1]["result"]["error"]
        .as_str()
        .is_some_and(|s| s.contains("unknown op")));

    // 3. Domain error inside valid JSONL request
    assert_eq!(lines[2]["id"], json!("bad-obs-1"));
    assert_eq!(lines[2]["ok"], Value::Bool(false));
    assert_eq!(lines[2]["authority_effect"], json!("none"));
    assert!(lines[2]["result"]["error"]
        .as_str()
        .is_some_and(|s| s.contains("dimension mismatch")));

    // 4. Subsequent valid line still succeeds (stream did not abort/panic)
    assert_eq!(lines[3]["id"], json!("ok-1"));
    assert_eq!(lines[3]["ok"], Value::Bool(true));
    assert_eq!(lines[3]["authority_effect"], json!("none"));
    assert_eq!(lines[3]["result"], json!({ "up": 0, "down": 0 }));
}
