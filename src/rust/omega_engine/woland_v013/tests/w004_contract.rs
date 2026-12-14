//! W-004 on `dispatch_profile(Profile::V004, "quarantine", ...)`.
//! A row is written only when the pattern signal and an independent danger
//! signal both match. Signal 2 alone does not select a lockdown. The written
//! status is CANDIDATE. AuthorityEffect stays None.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const ATTACHMENT_OPERAD: &str =
    "op_dbb295b2e7391546d24ea194534d6cf131434b0a8098369a3802b5eb1c685b60";
const EIGHT_GLYPH_TAPE: &str =
    "op_0cb858847960969e455bc647353c815573fb6daf9437c61772794f69916e9e9f";
const BOTH_HIGH_SETTLED: &str =
    "op_37f98b057720938a51c4591fd2e53afb77958e6bd2d9c5dbb896582b0df76dcd";
const BOTH_LOW_SETTLED: &str =
    "op_b81df8c7d094c260b467fd1ab79875b05979d88b576bf39b264ee27152c47096";

fn body(pattern: bool, danger: bool, independent: bool, severity: &str) -> Value {
    json!({
        "op": "record",
        "pattern_match": pattern,
        "danger_match": danger,
        "danger_independent": independent,
        "severity": severity,
        "operad_id": ATTACHMENT_OPERAD,
        "budget_state": "Settled",
        "tape_id": EIGHT_GLYPH_TAPE,
    })
}

fn quarantine(body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V004, "quarantine", body)
}

fn assert_authority_none(value: &Value) {
    assert_eq!(
        value["authority_effect"],
        woland_v013::quarantine::AUTHORITY_EFFECT
    );
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["lockdown_selected"], false);
}

fn assert_no_row(value: &Value) {
    assert_eq!(value["ok"], true);
    assert_eq!(value["quarantine_written"], false);
    assert!(value["status"].is_null());
    assert!(value["row"].is_null());
    assert_authority_none(value);
    let text = serde_json::to_string(value).unwrap();
    for token in [
        "DEFENSIVE_LOCKDOWN",
        "TWO_SIGNAL_COLLAPSE",
        "DIAGNOSTIC_ONLY",
        "QUARANTINED",
        "HOLD_OR_REPAIR",
    ] {
        assert!(!text.contains(token), "{token} in {text}");
    }
}

#[test]
fn two_signals_write_a_candidate_row_and_signal_2_alone_does_not_lock_down() {
    assert_eq!(Profile::parse("v004"), Some(Profile::V004));

    let high = quarantine(&body(true, true, true, "HIGH")).unwrap();
    assert_eq!(high["ok"], true);
    assert_eq!(high["quarantine_written"], true);
    assert_eq!(high["signal_2_alone"], false);
    assert_eq!(high["status"], "CANDIDATE");
    assert_eq!(high["row"]["status"], "CANDIDATE");
    assert_eq!(high["row"]["quarantine_id"], BOTH_HIGH_SETTLED);
    assert_eq!(high["row"]["operad_id"], ATTACHMENT_OPERAD);
    assert_eq!(high["row"]["tape_id"], EIGHT_GLYPH_TAPE);
    assert_eq!(high["row"]["budget_state"], "Settled");
    assert_eq!(high["row"]["pattern_match"], true);
    assert_eq!(high["row"]["danger_match"], true);
    assert_eq!(high["row"]["danger_independent"], true);
    assert_eq!(high["row"]["severity"], "HIGH");
    assert_authority_none(&high);

    let low = quarantine(&body(true, true, true, "LOW")).unwrap();
    assert_eq!(low["quarantine_written"], true);
    assert_eq!(low["status"], "CANDIDATE");
    assert_eq!(low["row"]["status"], "CANDIDATE");
    assert_eq!(low["row"]["quarantine_id"], BOTH_LOW_SETTLED);
    assert_ne!(low["row"]["quarantine_id"], BOTH_HIGH_SETTLED);
    assert_authority_none(&low);

    let signal_2 = quarantine(&body(false, true, true, "HIGH")).unwrap();
    assert_eq!(signal_2["signal_2_alone"], true);
    assert_eq!(signal_2["pattern_match"], false);
    assert_eq!(signal_2["danger_match"], true);
    assert_eq!(signal_2["danger_independent"], true);
    assert_eq!(signal_2["severity"], "HIGH");
    assert_no_row(&signal_2);

    let critical = quarantine(&body(false, true, true, "CRITICAL")).unwrap();
    assert_eq!(critical["signal_2_alone"], true);
    assert_eq!(critical["severity"], "CRITICAL");
    assert_no_row(&critical);

    for (pattern, danger, independent) in [
        (true, false, true),
        (false, false, true),
        (true, true, false),
    ] {
        let value = quarantine(&body(pattern, danger, independent, "HIGH")).unwrap();
        assert_eq!(
            value["quarantine_written"], false,
            "{pattern} {danger} {independent}"
        );
        assert_eq!(
            value["signal_2_alone"], false,
            "{pattern} {danger} {independent}"
        );
        assert_no_row(&value);
    }

    assert!(quarantine(&body(true, true, true, "HIGH")).is_ok());
    assert_eq!(
        dispatch_profile(Profile::V004, "mine-operads", &json!({})).unwrap_err(),
        "unknown command: mine-operads"
    );
    assert_eq!(
        dispatch_profile(Profile::V004, "screen", &json!({})).unwrap_err(),
        "unknown command: screen"
    );
}

#[test]
fn signal_2_alone_selecting_a_lockdown_is_refused() {
    let mut status = body(false, true, true, "HIGH");
    status
        .as_object_mut()
        .unwrap()
        .insert("status".to_string(), json!("DEFENSIVE_LOCKDOWN"));
    let err = quarantine(&status).unwrap_err();
    assert!(err.contains("extra property: status"), "{err}");
    assert!(err.contains("lockdown_selected=false"), "{err}");
    assert!(err.contains("quarantine_written=false"), "{err}");

    let mut flag = body(false, true, true, "CRITICAL");
    flag.as_object_mut()
        .unwrap()
        .insert("lockdown_selected".to_string(), json!(true));
    let err = quarantine(&flag).unwrap_err();
    assert!(err.contains("extra property: lockdown_selected"), "{err}");
    assert!(err.contains("lockdown_selected=false"), "{err}");
    assert!(err.contains("quarantine_written=false"), "{err}");

    let err = quarantine(&json!({"op": "lockdown"})).unwrap_err();
    assert!(err.contains("unknown op: lockdown"), "{err}");
    assert!(err.contains("lockdown_selected=false"), "{err}");
    assert!(err.contains("quarantine_written=false"), "{err}");
}
