//! Ported v007 tests, run against the v007 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V007, cmd, body)
}

fn dry(candidate: Value) -> Result<Value, String> {
    dispatch("symbol", &json!({"op":"dry_run","candidate":candidate}))
}

#[test]
fn refusal_and_replay_are_exclusive_and_empty_is_refused() {
    let rejected = dry(json!({"disposition":"refuse"})).unwrap();
    assert_eq!(rejected["row"]["refusal"], "CANDIDATE_REFUSED");
    assert_eq!(rejected["row"].get("replay_id"), Some(&Value::Null));
    let replay = dry(json!({"disposition":"Refuse"})).unwrap();
    assert_eq!(replay["row"].get("refusal"), Some(&Value::Null));
    assert!(replay["row"]["replay_id"]
        .as_str()
        .unwrap()
        .starts_with("op_"));
    assert_eq!(dry(json!({})).unwrap_err(), "EMPTY_CANDIDATE");
}

#[test]
fn canonical_digest_preserves_array_order_and_ignores_key_order() {
    let a: Value = serde_json::from_str(r#"{"z":["λ",2],"a":1}"#).unwrap();
    let b: Value = serde_json::from_str(r#"{"a":1,"z":["λ",2]}"#).unwrap();
    assert_eq!(dry(a.clone()).unwrap(), dry(b).unwrap());
    assert_ne!(
        dry(a).unwrap()["row"]["replay_id"],
        dry(json!({"a":1,"z":[2,"λ"]})).unwrap()["row"]["replay_id"]
    );
    assert!(dry(json!({"nested":[{"bad":1.0}]})).is_err());
}

#[test]
fn manifest_has_no_symbol_host_runtime_dependency() {
    let manifest =
        std::fs::read_to_string(concat!(env!("CARGO_MANIFEST_DIR"), "/Cargo.toml")).unwrap();
    assert!(!manifest.contains("symbol_host_runtime"));
}
