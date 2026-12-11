//! Ported v009 tests, run against the v009 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V009, cmd, body)
}

fn go(m: &str, c: &str, s: Value, d: Value, b: Value) -> Result<Value, String> {
    dispatch(
        "tower",
        &json!({"op":"move","move":m,"change":c,"s":s,"d":d,"b":b}),
    )
}

#[test]
fn unchanged_moves_never_write_the_demand_step() {
    let prior = json!({"n":6,"d":-8});
    for m in ["discharge", "build", "enlarge", "refuse"] {
        for change in ["none", "xrx"] {
            let got = go(m, change, prior.clone(), json!(-2), json!({"n":1,"d":4})).unwrap();
            let write = change == "none" && matches!(m, "discharge" | "build");
            assert_eq!(got.get("authorized_by"), Some(&Value::Null));
            assert_eq!(
                got["row"]["move"],
                if change == "xrx" { "refuse" } else { m }
            );
            assert_eq!(got["row"]["demand_step_written"], write);
            assert_eq!(
                got["row"]["demand"],
                if write {
                    json!({"n":3,"d":2})
                } else {
                    prior.clone()
                }
            );
        }
    }
}

#[test]
fn integer_lattice_matches_the_two_writing_moves() {
    for s in -3..=3 {
        for d in -3..=3 {
            for b in -3..=3 {
                for m in ["discharge", "build"] {
                    let got = go(m, "none", json!(s), json!(d), json!(b)).unwrap();
                    assert_eq!(got["row"]["demand"], s - d + b);
                }
            }
        }
    }
}

#[test]
fn malformed_numbers_are_refused_even_when_demand_would_be_held() {
    for bad in [
        json!(1.0),
        json!(false),
        json!("1"),
        json!({"n":1,"d":0}),
        json!({"n":0,"d":1.0}),
        json!({"n":1,"extra":1}),
        json!({"n":1,"d":2,"x":true}),
    ] {
        assert!(go("enlarge", "xrx", json!(0), bad, json!(0)).is_err());
    }
}
