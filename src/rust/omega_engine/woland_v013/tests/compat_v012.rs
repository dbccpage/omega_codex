//! Ported v012 tests, run against the v012 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V012, cmd, body)
}

fn lookup(body: Value) -> Result<Value, String> {
    dispatch("catalog", &body)
}

#[test]
fn stage_two_has_the_source_dependencies_executor_and_inactive_seat() {
    let reply = lookup(json!({"kind":"stage","file":"stage_2_ideation.yaml"})).unwrap();
    let row = &reply["row"];
    assert_eq!(row["id"], 2);
    assert_eq!(row["requires"], json!([1]));
    assert_eq!(row["executor"], "model");
    assert_eq!(row["seat_label"], "seat_begemot");
    assert_eq!(
        row["source"]["blob"],
        "2cd2e5d79f4165d28b33e02912898232db099c42"
    );
    assert_eq!(reply["seat_dispatched"], false);
    let first = lookup(json!({"kind":"stage","file":"stage_1_admit.yaml"})).unwrap();
    assert_eq!(first["row"]["seat_label"], Value::Null);
    assert_eq!(first["row"]["requires"], json!([]));
}

#[test]
fn mode_two_resolves_a_contract_and_mode_eighteen_keeps_the_question_open() {
    let reply = lookup(json!({"kind":"mode","id":2})).unwrap();
    assert_eq!(
        reply["row"]["file"],
        "mode_02_packets_and_sealed_envelopes/contract.yaml"
    );
    assert_eq!(
        reply["row"]["source"]["blob"],
        "297b5d9fe5f7d79ccdb5add689aa93f6d7a8a8b6"
    );
    let eighteen = lookup(json!({"kind":"mode","id":18})).unwrap();
    assert_eq!(eighteen["next_w_1"], "OPEN");
    assert_eq!(eighteen["mode_executed"], false);
    assert_eq!(eighteen["authorized_by"], Value::Null);
}

#[test]
fn refuses_execution_dispatch_and_stage_aliases() {
    for key in ["execute", "dispatch_seat", "close_next_w_1", "tape"] {
        let mut body = json!({"kind":"mode","id":18});
        body[key] = json!(true);
        assert_eq!(lookup(body).unwrap_err(), format!("extra property: {key}"));
    }
    for file in ["CHECK", "stage_2", "../stage_2_ideation.yaml", ""] {
        assert_eq!(
            lookup(json!({"kind":"stage","file":file})).unwrap_err(),
            "unknown PFP stage file"
        );
    }
    assert_eq!(
        lookup(json!({"kind":"execute","id":2})).unwrap_err(),
        "unknown catalog kind"
    );
    assert_eq!(
        dispatch("dispatch-seat", &json!({})).unwrap_err(),
        "unknown command: dispatch-seat"
    );
}

#[test]
fn mode_numbers_and_exact_keys_reject_coercion() {
    for id in [json!(2.0), json!("2"), json!(true), Value::Null] {
        assert_eq!(
            lookup(json!({"kind":"mode","id":id})).unwrap_err(),
            "property id must be an integer"
        );
    }
    for id in [json!(-1), json!(0), json!(21), json!(u64::MAX)] {
        assert_eq!(
            lookup(json!({"kind":"mode","id":id})).unwrap_err(),
            "unknown PFP mode id"
        );
    }
    assert_eq!(
        lookup(json!({"kind":"stage","id":2})).unwrap_err(),
        "missing property: file"
    );
    assert_eq!(
        lookup(json!({"kind":"mode","file":"stage_2_ideation.yaml"})).unwrap_err(),
        "missing property: id"
    );
    assert_eq!(
        lookup(json!({"kind":"stage","file":null})).unwrap_err(),
        "property file must be a string"
    );
    assert_eq!(
        lookup(json!({"file":"stage_1_admit.yaml"})).unwrap_err(),
        "missing property: kind"
    );
}
