//! W-006 on `dispatch_profile(Profile::V006, "lean", ...)`.
//! One Lean snippet whose source is exactly `import Init`. The recorded
//! checker exit for that snippet is 0, with both streams empty.
//! AuthorityEffect stays None. An absent local lean executable fails
//! closed (`LEAN_UNAVAILABLE`) and this test does not download one.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const SNIPPET: &str = "import Init";

fn lean(body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V006, "lean", body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["model_called"], false);
    assert_eq!(value["env_read"], false);
    assert_eq!(value["socket_opened"], false);
    assert_eq!(value["historical_rows_updated"], false);
    assert_eq!(value["prompt_template_loaded"], false);
}

#[test]
fn import_init_records_snippet_and_checker_exit_code() {
    assert_eq!(Profile::parse("v006"), Some(Profile::V006));
    assert_eq!(SNIPPET.as_bytes(), b"import Init");

    let body = json!({"op": "check", "snippet": SNIPPET});
    assert!(body.get("exit").is_none());
    let value = match lean(&body) {
        Ok(value) => value,
        Err(err) => {
            assert!(
                err == "LEAN_UNAVAILABLE" || err == "LEAN_SPAWN_FAILED" || err == "LEAN_EXIT_MISSING",
                "unexpected checker error: {err}"
            );
            panic!("fail closed: {err}; no checker exit recorded; nothing was downloaded");
        }
    };

    assert_eq!(value["ok"], true);
    assert_eq!(value["row"]["snippet"], SNIPPET);
    assert_eq!(value["row"]["exit"], 0);
    assert_eq!(value["row"]["stdout_empty"], true);
    assert_eq!(value["row"]["stderr_empty"], true);
    assert_authority_none(&value);
    assert_eq!(
        value,
        json!({
            "ok": true,
            "row": {
                "snippet": "import Init",
                "exit": 0,
                "stdout_empty": true,
                "stderr_empty": true
            },
            "authority_effect": "None",
            "authorized_by": null,
            "historical_rows_updated": false,
            "socket_opened": false,
            "env_read": false,
            "prompt_template_loaded": false,
            "model_called": false,
            "cross_version_mining_equivalence": false,
            "next_w_1": "OPEN"
        })
    );
    assert_eq!(
        dispatch_profile(Profile::V006, "tape", &json!({})).unwrap_err(),
        "unknown command: tape"
    );
}

#[test]
fn different_snippet_is_refused_before_a_checker_exit() {
    for (snippet, reason) in [
        ("", "EMPTY_SNIPPET"),
        ("  \n", "EMPTY_SNIPPET"),
        ("import Std", "IMPORT_NOT_INIT"),
        ("import Init\nimport Init", "MULTIPLE_IMPORTS"),
        (" import Init", "IMPORT_NOT_INIT"),
        ("/- heading -/ import Lean", "IMPORT_NOT_INIT"),
        ("public import Std", "IMPORT_NOT_INIT"),
        ("import Init -- extra", "IMPORT_NOT_INIT"),
    ] {
        let err = lean(&json!({"op": "check", "snippet": snippet})).unwrap_err();
        assert_eq!(err, reason, "{snippet:?}");
        assert!(!err.contains("exit"), "{snippet:?} -> {err}");
    }

    let missing = lean(&json!({"op": "check"})).unwrap_err();
    assert_eq!(missing, "missing property: snippet");

    let supplied = lean(&json!({
        "op": "check",
        "snippet": SNIPPET,
        "exit": 0
    }))
    .unwrap_err();
    assert_eq!(supplied, "extra property: exit");
}
