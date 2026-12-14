//! W-012 contract on `dispatch_profile(Profile::V012, "catalog", ...)`.
//! One registration returns a requested stage row or mode path as data.
//! AuthorityEffect stays None. The lookup does not run the pipeline, does
//! not dispatch an inactive seat, and does not treat a mode title as a
//! mathematical result.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const V001_STAGE_TOKENS: [&str; 7] = [
    "INTAKE",
    "PROPOSE",
    "CHECK",
    "CRITIQUE",
    "INTEGRATE",
    "MINE",
    "SEAL",
];

fn catalog(body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V012, "catalog", body)
}

fn assert_inert_registration(value: &Value) {
    assert_eq!(value["ok"], true);
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
    assert_eq!(value["historical_rows_updated"], false);
    assert_eq!(value["socket_opened"], false);
    assert_eq!(value["env_read"], false);
    assert_eq!(value["prompt_template_loaded"], false);
    assert_eq!(value["model_called"], false);
    assert_eq!(value["cross_version_mining_equivalence"], false);
    assert_eq!(value["next_w_1"], "OPEN");
    assert_eq!(value["stage_executed"], false);
    assert_eq!(value["seat_dispatched"], false);
    assert_eq!(value["mode_executed"], false);
    assert!(value["row"].is_object());
}

#[test]
fn stage_2_ideation_and_mode_2_return_one_registered_row() {
    assert_eq!(Profile::parse("v012"), Some(Profile::V012));

    let stage = catalog(&json!({"kind": "stage", "file": "stage_2_ideation.yaml"}))
        .expect("stage registration");
    assert_inert_registration(&stage);
    assert_eq!(
        stage,
        json!({
            "ok": true,
            "row": {
                "kind": "stage",
                "id": 2,
                "file": "stage_2_ideation.yaml",
                "requires": [1],
                "executor": "model",
                "seat_label": "seat_begemot",
                "source": {
                    "repository": "dbccpage/anomalon",
                    "revision": "9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e",
                    "path": "omega_engine_pfp/infrastructure/yaml/stages/stage_2_ideation.yaml",
                    "blob": "2cd2e5d79f4165d28b33e02912898232db099c42",
                    "index_path": "omega_engine_pfp/infrastructure/yaml/stages/README.md",
                    "index_blob": "aa872397b8f8fdf13a4a309cb8b282204cad0491"
                }
            },
            "authority_effect": "None",
            "authorized_by": null,
            "historical_rows_updated": false,
            "socket_opened": false,
            "env_read": false,
            "prompt_template_loaded": false,
            "model_called": false,
            "cross_version_mining_equivalence": false,
            "next_w_1": "OPEN",
            "stage_executed": false,
            "seat_dispatched": false,
            "mode_executed": false
        })
    );
    assert_eq!(stage["row"]["requires"], json!([1]));
    assert_eq!(stage["row"]["executor"], "model");
    assert_eq!(stage["row"]["seat_label"], "seat_begemot");
    assert!(stage["row"].get("modes").is_none());
    for token in V001_STAGE_TOKENS {
        assert_ne!(stage["row"]["file"], token);
        assert_ne!(stage["row"]["seat_label"], token);
    }

    let mode = catalog(&json!({"kind": "mode", "id": 2})).expect("mode registration");
    assert_inert_registration(&mode);
    assert_eq!(
        mode["row"]["file"],
        "mode_02_packets_and_sealed_envelopes/contract.yaml"
    );
    assert_eq!(
        mode["row"]["source"]["path"],
        "omega_engine_pfp/infrastructure/yaml/modes/mode_02_packets_and_sealed_envelopes/contract.yaml"
    );
    assert_eq!(mode["row"]["id"], 2);
    assert!(mode["row"].get("result").is_none());
    assert!(mode["row"].get("title").is_none());
    assert_eq!(stage["row"]["file"], "stage_2_ideation.yaml");
    assert_ne!(stage["row"]["file"], mode["row"]["file"]);
}

#[test]
fn pipeline_dispatch_execution_and_mode_title_are_refused() {
    for token in V001_STAGE_TOKENS {
        assert_eq!(
            catalog(&json!({"kind": "stage", "file": token})).expect_err("v001 stage token"),
            "unknown PFP stage file"
        );
    }
    assert_eq!(
        catalog(&json!({"kind": "stage_2_ideation.yaml", "file": "stage_2_ideation.yaml"}))
            .expect_err("pfp file name is not a stage token"),
        "unknown catalog kind"
    );

    let named = catalog(&json!({"kind": "mode", "id": 18})).expect("mode 18 is data");
    assert_inert_registration(&named);
    assert_eq!(
        named["row"]["file"],
        "mode_18_mub6_moduli_variety/contract.yaml"
    );
    assert_eq!(named["next_w_1"], "OPEN");
    assert_eq!(named["mode_executed"], false);
    assert_eq!(named["seat_dispatched"], false);
    assert_eq!(named["stage_executed"], false);
    assert!(named["row"].get("result").is_none());
    assert!(named["row"].get("value").is_none());
    assert!(named["row"].get("proof").is_none());
    let floated = serde_json::from_str(r#"{"kind":"mode","id":2.0}"#).expect("json");
    assert_eq!(
        catalog(&floated).expect_err("float id is not a mathematical result"),
        "property id must be an integer"
    );
    assert_eq!(
        catalog(&json!({"kind": "mode", "id": "mub6_moduli_variety"}))
            .expect_err("mode title is not an id"),
        "property id must be an integer"
    );
    assert_eq!(
        catalog(&json!({"kind": "mode", "title": "mub6_moduli_variety"}))
            .expect_err("mode title is not a lookup"),
        "missing property: id"
    );
    assert_eq!(
        catalog(&json!({"kind": "mode", "id": 18, "title": "mub6_moduli_variety"}))
            .expect_err("naming the title does not evaluate it"),
        "extra property: title"
    );
    assert_eq!(
        catalog(&json!({"kind": "mode", "id": 18, "close_next_w_1": true}))
            .expect_err("mode 18 does not close NEXT-W-1"),
        "extra property: close_next_w_1"
    );

    let inactive = catalog(&json!({"kind": "stage", "file": "stage_2_ideation.yaml"}))
        .expect("seat stays a label");
    assert_eq!(inactive["row"]["seat_label"], "seat_begemot");
    assert_eq!(inactive["seat_dispatched"], false);
    assert_eq!(inactive["stage_executed"], false);
    assert_eq!(inactive["model_called"], false);
    assert_eq!(
        catalog(&json!({
            "kind": "stage",
            "file": "stage_2_ideation.yaml",
            "dispatch_seat": true
        }))
        .expect_err("inactive seat is not dispatched"),
        "extra property: dispatch_seat"
    );
    assert_eq!(
        dispatch_profile(
            Profile::V012,
            "dispatch-seat",
            &json!({"seat": "seat_begemot"})
        )
        .expect_err("no seat command"),
        "unknown command: dispatch-seat"
    );

    assert_eq!(
        catalog(&json!({"kind": "execute", "id": 2})).expect_err("mode contract is not executed"),
        "unknown catalog kind"
    );
    assert_eq!(
        catalog(&json!({"kind": "mode", "id": 2, "execute": true}))
            .expect_err("execute flag is not a result"),
        "extra property: execute"
    );
    assert_eq!(
        dispatch_profile(Profile::V012, "tape", &json!({"stages": ["stage_2_ideation.yaml"]}))
            .expect_err("pfp file is not a v001 tape stage"),
        "unknown command: tape"
    );
}
