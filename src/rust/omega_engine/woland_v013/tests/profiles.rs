//! v013-native tests: profile selection, the default contract, and
//! the v001/v011 mining cross-rejection.

use serde_json::{json, Value};
use woland_v013::{dispatch, dispatch_profile, Profile};

fn trace() -> Value {
    json!({"trace_id": "t1", "stage_sequence": ["INTAKE", "CHECK"],
           "input_colours": ["Prompt"], "output_colour": "Audit",
           "arity": 1, "check_passed": true})
}

#[test]
fn each_mining_profile_rejects_the_others_input() {
    let traces_only = json!({"traces": [trace()]});
    let templated = json!({"traces": [trace()], "prompt_template_id": "single_slot"});
    // v001 accepts traces alone, refuses the template field.
    assert!(dispatch_profile(Profile::V001, "mine-operads", &traces_only).is_ok());
    assert_eq!(
        dispatch_profile(Profile::V001, "mine-operads", &templated).unwrap_err(),
        "extra property: prompt_template_id"
    );
    // v011 requires both fields.
    assert!(dispatch_profile(Profile::V011, "mine-operads", &templated).is_ok());
    assert_eq!(
        dispatch_profile(Profile::V011, "mine-operads", &traces_only).unwrap_err(),
        "missing property: prompt_template_id"
    );
    // The v013 default mining route is the v011 template-aware route.
    assert!(dispatch("mine-operads", &templated).is_ok());
    assert_eq!(
        dispatch("mine-operads", &traces_only).unwrap_err(),
        "missing property: prompt_template_id"
    );
}

#[test]
fn profiles_gate_their_command_sets() {
    // A command from another version is unknown under a compat profile.
    assert_eq!(
        dispatch_profile(Profile::V002, "tape", &json!({"op": "leave_recorded"})).unwrap_err(),
        "unknown command: tape"
    );
    assert_eq!(
        dispatch_profile(Profile::V012, "validate", &json!({})).unwrap_err(),
        "unknown command: validate"
    );
    // The default genome route is tested with an isolated store in genome_v005.rs.
    for cmd in [
        "validate", "canon", "mine-operads", "screen", "receipt", "budget",
        "tape", "quarantine", "lean", "symbol", "roster", "tower",
        "collapse", "catalog",
    ] {
        if let Err(err) = dispatch(cmd, &json!(null)) {
            assert_ne!(err, format!("unknown command: {cmd}"), "{cmd}");
        }
    }
}

#[test]
fn refusal_shape_split_is_v001_to_v004_vs_v005_onwards() {
    for profile in [Profile::V001, Profile::V002, Profile::V003, Profile::V004] {
        assert!(!profile.refusal_has_row(), "{profile:?}");
    }
    for profile in [
        Profile::V005, Profile::V006, Profile::V007, Profile::V008,
        Profile::V009, Profile::V010, Profile::V011, Profile::V012,
        Profile::V013,
    ] {
        assert!(profile.refusal_has_row(), "{profile:?}");
    }
}

#[test]
fn profile_names_parse_exactly() {
    for (text, profile) in [
        ("v001", Profile::V001), ("v012", Profile::V012), ("v013", Profile::V013),
    ] {
        assert_eq!(Profile::parse(text), Some(profile));
    }
    for bad in ["", "V001", "v1", "v014", "latest"] {
        assert_eq!(Profile::parse(bad), None, "{bad}");
    }
}
