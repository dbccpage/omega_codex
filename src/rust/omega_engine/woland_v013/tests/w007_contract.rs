//! W-007 on `dispatch_profile(Profile::V007, "symbol", ...)`.
//! A local Symbol Game shell returns a typed refusal or a replay id.
//! AuthorityEffect stays None. The v007 and v013 symbol sources have no
//! path dependency on symbol_host_runtime.

use serde_json::{json, Value};
use std::path::PathBuf;
use woland_v013::{dispatch_profile, Profile};

fn symbol(body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V007, "symbol", &body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
}

fn replay_id_of(value: &Value) -> &str {
    let id = value["row"]["replay_id"].as_str().expect("replay id");
    assert!(id.starts_with("op_"), "{id}");
    assert_eq!(id.len(), "op_".len() + 64, "{id}");
    assert!(
        id[3..].chars().all(|c| c.is_ascii_hexdigit()),
        "{id}"
    );
    id
}

#[test]
fn typed_refusal_or_replay_id_and_authority_effect_stays_none() {
    assert_eq!(Profile::parse("v007"), Some(Profile::V007));

    let refused = symbol(json!({
        "op": "dry_run",
        "candidate": {"disposition": "refuse", "id": "local"}
    }))
    .expect("typed refusal");
    assert_eq!(refused["ok"], true);
    assert_eq!(refused["row"]["refusal"], "CANDIDATE_REFUSED");
    assert!(refused["row"]["replay_id"].is_null());
    assert_eq!(
        refused["row"]["candidate"],
        json!({"disposition": "refuse", "id": "local"})
    );
    assert_authority_none(&refused);

    let body = json!({
        "op": "dry_run",
        "candidate": {"disposition": "Refuse"}
    });
    let replay = symbol(body.clone()).expect("replay id");
    assert_eq!(replay["ok"], true);
    assert!(replay["row"]["refusal"].is_null());
    assert_eq!(replay["row"]["candidate"]["disposition"], "Refuse");
    let replay_id = replay_id_of(&replay).to_string();
    assert_authority_none(&replay);
    assert_eq!(replay_id_of(&symbol(body).unwrap()), replay_id);

    let other = symbol(json!({
        "op": "dry_run",
        "candidate": {"z": ["λ", 2], "a": 1}
    }))
    .expect("second replay");
    assert!(other["row"]["refusal"].is_null());
    assert_ne!(replay_id_of(&other), replay_id);
    assert_authority_none(&other);

    assert_eq!(
        dispatch_profile(Profile::V007, "tape", &json!({})).unwrap_err(),
        "unknown command: tape"
    );
}

#[test]
fn symbol_sources_have_no_symbol_host_runtime_path() {
    let crate_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"));
    let sources = [
        crate_dir.join("src").join("symbol.rs"),
        crate_dir.join("..").join("woland_v007").join("src").join("lib.rs"),
        crate_dir
            .join("..")
            .join("woland_v007")
            .join("src")
            .join("main.rs"),
    ];
    for path in sources {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|err| panic!("read {}: {err}", path.display()));
        assert!(
            !text.contains("symbol_host_runtime"),
            "{} contains a symbol_host_runtime path",
            path.display()
        );
    }
}
