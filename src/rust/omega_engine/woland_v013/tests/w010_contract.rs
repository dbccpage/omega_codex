//! W-010 contract on `dispatch_profile(Profile::V010, "collapse", ...)`.
//! Adjacent identical idempotent labels collapse. Distinct labels keep
//! order. Separated repeats stay repeated. This is not a global operad
//! simplifier. AuthorityEffect stays None.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

fn collapse(body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V010, "collapse", body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["ok"], true);
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["historical_rows_updated"], false);
    assert_eq!(value["model_called"], false);
    assert_eq!(value["socket_opened"], false);
    assert_eq!(value["env_read"], false);
    assert_eq!(value["prompt_template_loaded"], false);
    assert_eq!(value["cross_version_mining_equivalence"], false);
    assert_eq!(value["next_w_1"], "OPEN");
}

#[test]
fn adjacent_identical_idempotent_labels_collapse_and_authority_effect_stays_none() {
    assert_eq!(Profile::parse("v010"), Some(Profile::V010));

    for (input, expected) in [
        (json!(["A", "A"]), json!(["A"])),
        (json!(["A", "A", "A"]), json!(["A"])),
        (json!(["A", "A", "B"]), json!(["A", "B"])),
        (json!(["B", "B", "A", "A", "B", "B"]), json!(["B", "A", "B"])),
        (json!([" ", " ", "  "]), json!([" ", "  "])),
        (json!(["A"]), json!(["A"])),
    ] {
        let got = collapse(&input).expect("collapse");
        assert_eq!(got["row"]["labels"], expected);
        assert_authority_none(&got);
        let again = collapse(&got["row"]["labels"]).expect("idempotent collapse");
        assert_eq!(again, got);
    }
}

#[test]
fn distinct_labels_keep_order() {
    for (input, expected) in [
        (json!(["A", "B"]), json!(["A", "B"])),
        (json!(["C", "B", "A"]), json!(["C", "B", "A"])),
        (json!(["A", "a"]), json!(["A", "a"])),
        (json!(["é", "e\u{301}"]), json!(["é", "e\u{301}"])),
    ] {
        let got = collapse(&input).expect("distinct");
        assert_eq!(got["row"]["labels"], expected);
        assert_authority_none(&got);
    }
}

#[test]
fn separated_repeats_stay_repeated() {
    for (input, expected) in [
        (json!(["A", "B", "A"]), json!(["A", "B", "A"])),
        (json!(["A", "B", "A", "A"]), json!(["A", "B", "A"])),
        (json!(["é", "e\u{301}", "é"]), json!(["é", "e\u{301}", "é"])),
        (json!(["B", "A", "B"]), json!(["B", "A", "B"])),
    ] {
        let got = collapse(&input).expect("separated");
        assert_eq!(got["row"]["labels"], expected);
        assert_ne!(got["row"]["labels"], json!(["A"]));
        assert_authority_none(&got);
        let again = collapse(&got["row"]["labels"]).expect("idempotent");
        assert_eq!(again["row"]["labels"], expected);
    }
}

#[test]
fn global_operad_simplifier_and_nonadjacent_collapse_are_refused() {
    let separated = collapse(&json!(["A", "B", "A"])).expect("separated stays");
    assert_eq!(separated["row"]["labels"], json!(["A", "B", "A"]));
    assert_ne!(separated["row"]["labels"], json!(["A", "B"]));
    assert_ne!(separated["row"]["labels"], json!(["A"]));
    assert_authority_none(&separated);

    let runs = collapse(&json!(["B", "B", "A", "A", "B"])).expect("runs");
    assert_eq!(runs["row"]["labels"], json!(["B", "A", "B"]));
    assert_ne!(runs["row"]["labels"], json!(["B", "A"]));
    assert_ne!(runs["row"]["labels"], json!(["A", "B"]));
    assert_authority_none(&runs);

    assert_eq!(
        collapse(&json!({"op": "labels", "labels": ["A", "A"]})).expect_err("wrapped"),
        "body must be an array"
    );
    assert_eq!(
        collapse(&json!({"op": "simplify", "arity": 1, "labels": ["A", "B", "A"]}))
            .expect_err("operad"),
        "body must be an array"
    );
    assert_eq!(
        dispatch_profile(Profile::V010, "simplify", &json!(["A", "B", "A"])).expect_err("command"),
        "unknown command: simplify"
    );
    assert_eq!(
        dispatch_profile(Profile::V010, "mine-operads", &json!(["A", "A"])).expect_err("mine"),
        "unknown command: mine-operads"
    );

    assert_eq!(collapse(&json!([])).expect_err("empty"), "EMPTY_LABEL_LIST");
    assert_eq!(
        collapse(&json!(["A", ""])).expect_err("blank"),
        "NONEMPTY_LABEL_REQUIRED"
    );
    assert_eq!(
        collapse(&json!(["A", false])).expect_err("bool"),
        "NONEMPTY_LABEL_REQUIRED"
    );
    assert_eq!(
        collapse(&json!(["A", 0.0])).expect_err("number"),
        "NONEMPTY_LABEL_REQUIRED"
    );
    assert_eq!(
        collapse(&json!(["A", null])).expect_err("null"),
        "NONEMPTY_LABEL_REQUIRED"
    );
}
