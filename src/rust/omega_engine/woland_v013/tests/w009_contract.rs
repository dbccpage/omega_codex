//! W-009 contract on `dispatch_profile(Profile::V009, "tower", ...)`.
//! Moves are discharge, build, enlarge, and refuse.
//! `authorized_by` stays null. AuthorityEffect stays None.
//! The v009 command is `tower`. Only discharge and build with `change`
//! equal to `none` write `s - d + b`. A held step keeps `s` unchanged.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

fn tower(body: Value) -> Result<Value, String> {
    dispatch_profile(Profile::V009, "tower", &body)
}

fn move_body(mov: &str, change: &str, s: Value, d: Value, b: Value) -> Value {
    json!({"op":"move","move":mov,"change":change,"s":s,"d":d,"b":b})
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["ok"], true);
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["model_called"], false);
    assert_eq!(value["historical_rows_updated"], false);
    assert_eq!(value["socket_opened"], false);
    assert_eq!(value["env_read"], false);
    assert_eq!(value["prompt_template_loaded"], false);
    assert_eq!(value["cross_version_mining_equivalence"], false);
    assert_eq!(value["next_w_1"], "OPEN");
}

fn assert_step(mov: &str, change: &str, s: Value, d: Value, b: Value, demand: Value, written: bool) {
    let got = tower(move_body(mov, change, s.clone(), d.clone(), b.clone())).expect(mov);
    let actual = if change == "xrx" { "refuse" } else { mov };
    assert_authority_none(&got);
    assert_eq!(got["row"]["requested_move"], mov);
    assert_eq!(got["row"]["move"], actual);
    assert_eq!(got["row"]["change"], change);
    assert_eq!(got["row"]["s"], s);
    assert_eq!(got["row"]["d"], d);
    assert_eq!(got["row"]["b"], b);
    assert_eq!(got["row"]["demand"], demand);
    assert_eq!(got["row"]["demand_step_written"], written);
}

#[test]
fn four_moves_discharge_build_enlarge_refuse_and_authority_effect_stays_none() {
    assert_eq!(Profile::parse("v009"), Some(Profile::V009));

    let prior = json!({"n": 6, "d": -8});
    let part = json!({"n": 1, "d": 4});
    let written_rational = json!({"n": 3, "d": 2});
    for mov in ["discharge", "build", "enlarge", "refuse"] {
        let writes = matches!(mov, "discharge" | "build");
        assert_step(
            mov,
            "none",
            json!(3),
            json!(2),
            json!(4),
            if writes { json!(5) } else { json!(3) },
            writes,
        );
        assert_step(mov, "xrx", json!(3), json!(2), json!(4), json!(3), false);
        assert_step(
            mov,
            "none",
            prior.clone(),
            json!(-2),
            part.clone(),
            if writes {
                written_rational.clone()
            } else {
                prior.clone()
            },
            writes,
        );
        assert_step(
            mov,
            "xrx",
            prior.clone(),
            json!(-2),
            part.clone(),
            prior.clone(),
            false,
        );
        assert_step(
            mov,
            "none",
            json!(-5),
            json!(3),
            json!(-2),
            if writes { json!(-10) } else { json!(-5) },
            writes,
        );
    }

    let discharge = tower(move_body(
        "discharge",
        "none",
        json!(3),
        json!(2),
        json!(4),
    ))
    .expect("discharge envelope");
    assert_eq!(
        discharge,
        json!({
            "ok": true,
            "row": {
                "requested_move": "discharge",
                "move": "discharge",
                "change": "none",
                "s": 3,
                "d": 2,
                "b": 4,
                "demand": 5,
                "demand_step_written": true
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

    assert_step(
        "discharge",
        "none",
        json!({"n": 4, "d": 2}),
        json!(0),
        json!(0),
        json!({"n": 2, "d": 1}),
        true,
    );
    assert_step(
        "build",
        "none",
        json!({"n": -2, "d": -4}),
        json!(0),
        json!(0),
        json!({"n": 1, "d": 2}),
        true,
    );
    assert_step(
        "discharge",
        "none",
        json!(-1),
        json!({"n": 1, "d": 2}),
        json!(0),
        json!({"n": -3, "d": 2}),
        true,
    );
    assert_step(
        "enlarge",
        "none",
        json!({"n": 4, "d": 2}),
        json!(0),
        json!(0),
        json!({"n": 4, "d": 2}),
        false,
    );

    let eighty = format!("1{}", "0".repeat(80));
    let neg_eighty = format!("-{eighty}");
    let written_large = format!("2{}19", "0".repeat(78));
    let large = serde_json::from_str::<Value>(&format!(
        r#"{{"op":"move","move":"discharge","change":"none","s":{eighty},"d":{neg_eighty},"b":19}}"#
    ))
    .expect("large body");
    let got = tower(large).expect("large discharge");
    assert_authority_none(&got);
    assert_eq!(got["row"]["demand_step_written"], true);
    assert_eq!(
        got["row"]["demand"],
        serde_json::from_str::<Value>(&written_large).expect("large demand")
    );
    let held = serde_json::from_str::<Value>(&format!(
        r#"{{"op":"move","move":"enlarge","change":"xrx","s":{eighty},"d":{neg_eighty},"b":19}}"#
    ))
    .expect("held body");
    let held = tower(held).expect("large hold");
    assert_authority_none(&held);
    assert_eq!(held["row"]["move"], "refuse");
    assert_eq!(held["row"]["requested_move"], "enlarge");
    assert_eq!(held["row"]["demand_step_written"], false);
    assert_eq!(
        held["row"]["demand"],
        serde_json::from_str::<Value>(&eighty).expect("held demand")
    );
}

#[test]
fn unknown_move_and_authorized_by_injection_are_refused() {
    let base = json!({"op":"move","move":"discharge","change":"none","s":3,"d":2,"b":4});
    assert_eq!(
        tower(json!({"op":"move","move":"hold","change":"none","s":3,"d":2,"b":4})).unwrap_err(),
        "UNKNOWN_MOVE"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"discharge","change":"other","s":3,"d":2,"b":4}))
            .unwrap_err(),
        "UNKNOWN_CHANGE"
    );
    let mut injected = base.clone();
    injected
        .as_object_mut()
        .unwrap()
        .insert("authorized_by".to_string(), json!("actor"));
    assert_eq!(
        tower(injected).unwrap_err(),
        "extra property: authorized_by"
    );
    assert_eq!(
        tower(json!({"op":"look","move":"discharge","change":"none","s":1,"d":0,"b":0})).unwrap_err(),
        "unknown op: look"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"enlarge","change":"xrx","s":0.5,"d":0,"b":0})).unwrap_err(),
        "INTEGER_REQUIRED"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"enlarge","change":"none","s":0,"d":true,"b":0})).unwrap_err(),
        "INTEGER_REQUIRED"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"refuse","change":"none","s":0,"d":0,"b":"1"})).unwrap_err(),
        "INTEGER_REQUIRED"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"refuse","change":"none","s":{"n":1,"d":0},"d":0,"b":0}))
            .unwrap_err(),
        "ZERO_DENOMINATOR"
    );
    assert_eq!(
        tower(json!({"op":"move","move":"build","change":"none","s":0,"d":0,"b":{"n":1,"q":2}}))
            .unwrap_err(),
        "missing property: d"
    );
    assert_eq!(
        dispatch_profile(Profile::V009, "roster", &json!({})).unwrap_err(),
        "unknown command: roster"
    );
    assert_eq!(
        dispatch_profile(Profile::V009, "tape", &base).unwrap_err(),
        "unknown command: tape"
    );
}
