//! W-002 contract through `dispatch_profile(Profile::V002, ...)`.
//! AuthorityEffect: None.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

fn budget(body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V002, "budget", &body)
}

#[test]
fn three_budget_states_at_integer_spend_zero() {
    let preflight = budget(json!({"op": "preflight_refuse"})).unwrap();
    let unknown = budget(json!({"op": "outcome_unknown", "reserved_microusd": 30})).unwrap();
    let settled = budget(json!({"op": "settle", "spend_microusd": 0})).unwrap();

    assert_eq!(preflight["ok"], true);
    assert_eq!(preflight["state"], "PreflightRefused");
    assert_eq!(preflight["spend_microusd"], 0);
    assert_eq!(preflight["reserved_microusd"], 0);
    assert_eq!(preflight["reservation_released"], true);
    assert_eq!(preflight["authority_effect"], "None");
    assert_eq!(preflight["authorized_by"], Value::Null);

    assert_eq!(unknown["ok"], true);
    assert_eq!(unknown["state"], "OutcomeUnknown");
    assert_eq!(unknown["spend_microusd"], 0);
    assert_eq!(unknown["reserved_microusd"], 30);
    assert_eq!(unknown["reservation_released"], false);
    assert_eq!(unknown["authority_effect"], "None");
    assert_eq!(unknown["authorized_by"], Value::Null);

    assert_eq!(settled["ok"], true);
    assert_eq!(settled["state"], "Settled");
    assert_eq!(settled["spend_microusd"], 0);
    assert_eq!(settled["reserved_microusd"], 0);
    assert_eq!(settled["reservation_released"], true);
    assert_eq!(settled["authority_effect"], "None");
    assert_eq!(settled["authorized_by"], Value::Null);

    let states = [
        preflight["state"].as_str().unwrap(),
        unknown["state"].as_str().unwrap(),
        settled["state"].as_str().unwrap(),
    ];
    assert_eq!(
        states,
        ["PreflightRefused", "OutcomeUnknown", "Settled"]
    );

    assert_eq!(
        budget(json!({"op": "settle", "spend_microusd": 0.0})).unwrap_err(),
        "float in hashed field"
    );
}

#[test]
fn near_miss_refund_nonzero_settled_and_paid_dispatch() {
    let unknown = budget(json!({"op": "outcome_unknown", "reserved_microusd": 30})).unwrap();
    assert_eq!(unknown["state"], "OutcomeUnknown");
    assert_eq!(unknown["spend_microusd"], 0);
    assert_eq!(unknown["reserved_microusd"], 30);
    assert_eq!(unknown["reservation_released"], false);

    assert_eq!(
        budget(json!({
            "op": "refund",
            "state": "OutcomeUnknown",
            "reserved_microusd": unknown["reserved_microusd"],
        }))
        .unwrap_err(),
        "OUTCOME_UNKNOWN_NO_REFUND"
    );

    let still_held = budget(json!({"op": "outcome_unknown", "reserved_microusd": 30})).unwrap();
    assert_eq!(still_held["state"], "OutcomeUnknown");
    assert_eq!(still_held["spend_microusd"], 0);
    assert_eq!(still_held["reserved_microusd"], 30);
    assert_eq!(still_held["reservation_released"], false);
    assert_eq!(still_held["authority_effect"], "None");

    assert_eq!(
        budget(json!({"op": "settle", "spend_microusd": 1})).unwrap_err(),
        "Settled spend must be integer 0"
    );
    assert_eq!(
        budget(json!({"op": "settle", "spend_microusd": -1})).unwrap_err(),
        "Settled spend must be integer 0"
    );
    assert_eq!(
        budget(json!({"op": "paid_dispatch"})).unwrap_err(),
        "PAID_DISPATCH_OFF"
    );
}
