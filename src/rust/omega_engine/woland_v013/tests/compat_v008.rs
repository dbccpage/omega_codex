//! Ported v008 tests, run against the v008 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V008, cmd, body)
}

const SOURCE_ORDER: [&str; 22] = [
    "hella",
    "azazello",
    "natasha",
    "yaroslava",
    "begemot",
    "jeremy",
    "koroviev",
    "annushka",
    "polina",
    "bengalsky",
    "stravinsky",
    "liudmila",
    "levy_matvei",
    "aphranius",
    "pontius_pilate",
    "mark_ratslayer",
    "yeshua",
    "margarita",
    "abadonna",
    "master",
    "woland",
    "bezdomny",
];

fn bind(seats: Value) -> Result<Value, String> {
    dispatch("roster", &json!({"op":"bind","seats":seats}))
}

#[test]
fn all_22_source_names_are_bound_in_order_without_dispatch() {
    let result = bind(json!(SOURCE_ORDER)).unwrap();
    assert_eq!(result["row"]["active"], json!(SOURCE_ORDER));
    assert_eq!(result["row"]["call_list"], json!(SOURCE_ORDER));
    assert_eq!(result["model_called"], false);
}

#[test]
fn every_drop_transposition_and_extra_label_is_refused_before_a_call_list() {
    for index in 0..SOURCE_ORDER.len() {
        let mut missing = SOURCE_ORDER.to_vec();
        missing.remove(index);
        assert_eq!(bind(json!(missing)).unwrap_err(), "ROSTER_MISMATCH");
        for other in index + 1..SOURCE_ORDER.len() {
            let mut swapped = SOURCE_ORDER;
            swapped.swap(index, other);
            assert_eq!(bind(json!(swapped)).unwrap_err(), "ROSTER_MISMATCH");
        }
    }
    for label in [
        "seat_begemot",
        "seat_koroviev",
        "seat_woland",
        "seat_margarita",
        "seat_the_master",
        "berlioz",
        "extra",
    ] {
        let mut extra = SOURCE_ORDER.to_vec();
        extra.push(label);
        assert_eq!(bind(json!(extra)).unwrap_err(), "ROSTER_MISMATCH");
    }
}

#[test]
fn review_flag_cannot_expand_the_roster() {
    let result = dispatch(
        "roster",
        &json!({"op":"bind","seats":SOURCE_ORDER,"review":true}),
    );
    assert_eq!(result.unwrap_err(), "extra property: review");
}
