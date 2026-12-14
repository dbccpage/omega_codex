//! W-008 contract on `dispatch_profile(Profile::V008, "roster", ...)`.
//! AuthorityEffect: None. The v008 command is `roster`.
//! The 22 primary Teamwork seats bind only in the recorded order.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const SEATS: [&str; 22] = [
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

const INACTIVE: [&str; 4] = [
    "berlioz",
    "nikanor_bosoy",
    "aloisy_mogarych",
    "professor_verdict",
];

fn roster(body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V008, "roster", &body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["model_called"], false);
}

#[test]
fn ordered_22_primary_seats_bind_and_authority_effect_stays_none() {
    let bound = roster(json!({"op": "bind", "seats": SEATS})).expect("roster");
    assert_eq!(bound["ok"], true);
    assert_authority_none(&bound);
    assert_eq!(bound["row"]["active"], json!(SEATS));
    assert_eq!(bound["row"]["call_list"], json!(SEATS));
    assert_eq!(bound["row"]["inactive_labels"], json!(INACTIVE));
    assert_eq!(bound["row"]["active"].as_array().unwrap().len(), 22);
}

#[test]
fn extra_name_is_refused() {
    let mut extra = SEATS.to_vec();
    extra.push("seat_woland");
    assert_eq!(
        roster(json!({"op": "bind", "seats": extra})).expect_err("extra"),
        "ROSTER_MISMATCH"
    );
}

#[test]
fn missing_name_is_refused() {
    let missing: Vec<&str> = SEATS.into_iter().filter(|seat| *seat != "bezdomny").collect();
    assert_eq!(missing.len(), 21);
    assert_eq!(
        roster(json!({"op": "bind", "seats": missing})).expect_err("missing"),
        "ROSTER_MISMATCH"
    );
}

#[test]
fn reordered_name_is_refused() {
    let mut reordered = SEATS;
    reordered.swap(0, 1);
    assert_ne!(reordered, SEATS);
    assert_eq!(
        roster(json!({"op": "bind", "seats": reordered})).expect_err("reordered"),
        "ROSTER_MISMATCH"
    );
}
