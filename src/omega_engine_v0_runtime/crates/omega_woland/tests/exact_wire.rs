use omega_woland::stage::exact::{rational, Rational};
use omega_woland::stage::strict_json;
use serde_json::{json, Value};

#[test]
fn quoted_rational_readers_reduce_the_same_exact_value() {
    for (raw, expected) in [
        ("2/6", "1/3"),
        ("0/1", "0"),
        ("1/1", "1"),
        ("-1/1", "-1"),
        ("1", "1"),
    ] {
        let typed = rational(raw).unwrap();
        let quoted = serde_json::to_string(raw).unwrap();
        let wire: Rational = serde_json::from_str(&quoted).unwrap();
        assert_eq!(typed.to_string(), expected);
        assert_eq!(wire.0, typed);
        assert_eq!(serde_json::to_value(&wire).unwrap(), json!(expected));
    }
    assert_eq!(rational("1/0"), None);
    assert!(serde_json::from_str::<Rational>("\"1/0\"").is_err());
}

#[test]
fn strict_native_integer_carrier_has_exact_endpoints_and_refusals() {
    for (raw, expected) in [
        ("-9223372036854775808", i64::MIN),
        ("9223372036854775807", i64::MAX),
        ("9007199254740993", 9007199254740993),
    ] {
        let parsed = strict_json::parse(raw.as_bytes()).unwrap();
        assert_eq!(parsed.as_i64(), Some(expected));
        assert_eq!(parsed.to_string(), raw);
    }
    for raw in [
        "-9223372036854775809",
        "9223372036854775808",
        "true",
        "false",
        "\"1\"",
        "1.0",
    ] {
        let parsed = strict_json::parse(raw.as_bytes()).unwrap();
        assert_eq!(parsed.as_i64(), None, "{raw}");
    }
    for raw in [
        b"{\"x\":1,\"x\":2}".as_slice(),
        b"{\"outer\":{\"x\":1,\"x\":2}}",
    ] {
        let error = strict_json::parse(raw).unwrap_err();
        assert_eq!(error, "duplicate JSON key: x");
    }
    let lexical = strict_json::parse(b"9007199254740993.000").unwrap();
    assert_eq!(lexical.to_string(), "9007199254740993.000");
    assert_ne!(lexical, Value::Bool(true));
}
