//! Python-frozen golden cases for the Woland residual laws and research policy.
//! AuthorityEffect: None.

use omega_woland::{research_policy, residual_licensing};
use serde_json::{json, Value};

fn cases(family: &str) -> Vec<Value> {
    let doc: Value =
        serde_json::from_str(include_str!("fixtures/python_woland_domain_laws_v1.json"))
            .expect("golden fixture is JSON");
    doc["cases"][family].as_array().expect("family").clone()
}

fn run(operation: &str, payload: Value) -> Value {
    match residual_licensing::dispatch(operation, &payload)
        .or_else(|| research_policy::dispatch(operation, &payload))
        .expect("known operation")
    {
        Ok(value) => value,
        Err(refusal) => panic!("{operation}: {refusal:?}"),
    }
}

#[test]
fn licensing_matches_python() {
    for case in cases("licensing") {
        let got = run("licensing_propose", json!({"input": case["input"]}));
        assert_eq!(got["admissible"], case["admissible"], "{case}");
        assert_eq!(got["token"], case["token"], "{case}");
        assert_eq!(got["reasons"], case["reasons"], "{case}");
    }
}

#[test]
fn valuation_classes_match_python() {
    for case in cases("valuation") {
        let got = run(
            "valuation_classify",
            json!({"valuation": case["valuation"]}),
        );
        for key in ["is_measured", "is_exact_coboundary", "has_defects"] {
            assert_eq!(got[key], case[key], "{key}: {case}");
        }
    }
}

#[test]
fn absorb_matches_python() {
    for case in cases("absorb") {
        let got = run(
            "residual_absorb",
            json!({"left": case["left"], "right": case["right"]}),
        );
        assert_eq!(got, case["absorbed"], "{case}");
    }
}

#[test]
fn claim_classification_matches_python() {
    for case in cases("classify") {
        let got = run(
            "claims_classify",
            json!({"mechanization_classes": [case["mechanization_class"]]}),
        );
        assert_eq!(got[0]["kind"], case["kind"], "{case}");
        assert_eq!(got[0]["claim_ceiling"], case["claim_ceiling"], "{case}");
    }
}

#[test]
fn obligations_and_stages_match_python() {
    for case in cases("obligations") {
        assert_eq!(
            run("obligations_derive", json!({"claims": case["claims"]})),
            case["rows"]
        );
    }
    for case in cases("stages") {
        let plan = run(
            "stages_recompute",
            json!({"obligations": case["obligations"], "dev_only": case["dev_only"]}),
        );
        for key in ["required", "skipped", "notes"] {
            assert_eq!(plan[key], case[key], "{key}: {case}");
        }
        let kinds: Vec<Value> = case["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .map(|o| o["kind"].clone())
            .collect();
        assert_eq!(
            run("stages_for_obligations", json!({"kinds": kinds})),
            case["for_kinds"]
        );
    }
}

#[test]
fn transitions_match_python() {
    for case in cases("transitions") {
        let got = run("transition_validate", json!({"event": case["event"]}));
        match case["refusal"].as_object() {
            None => assert_eq!(got["refusal"], Value::Null, "{case}"),
            Some(expected) => {
                assert_eq!(got["refusal"]["code"], expected["code"], "{case}");
                assert_eq!(got["refusal"]["message"], expected["message"], "{case}");
            }
        }
    }
}

#[test]
fn authorization_matches_python() {
    for case in cases("authorization") {
        let got = run("authorization_check", json!({"receipt": case["receipt"]}));
        assert_eq!(got["result_token"], case["result_token"], "{case}");
        let message = got["refusal"]["message"].clone();
        assert_eq!(message, case["message"], "{case}");
    }
}

#[test]
fn oears_job_steps_match_python() {
    let doc: Value = serde_json::from_str(include_str!("fixtures/python_oears_job_v1.json"))
        .expect("golden fixture is JSON");
    for case in doc["cases"].as_array().unwrap() {
        let got = omega_woland::oears_job::dispatch(
            "job_step",
            &json!({"state": case["state"], "step": case["step"]}),
        )
        .unwrap();
        assert_eq!(got["to"], case["to"], "{case}");
        assert_eq!(got["refusal"], case["refusal"], "{case}");
    }
}
