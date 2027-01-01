//! Parity with the frozen Python certifier outputs. AuthorityEffect: None.
//!
//! `fixtures/level_engine_ladder_golden.json` holds the Python engine's
//! outputs on record_reading's two steps and on one mutation per condition
//! (the unit-level twin of injections I18 to I34), including the map
//! replacements the Python tests made by monkeypatching (I20, I26, I27, I28).

use super::*;

const GOLDEN: &str = include_str!("../../../fixtures/level_engine_ladder_golden.json");

fn golden() -> Value {
    serde_json::from_str(GOLDEN).expect("golden fixture parses")
}

fn pinned_for(inputs: &Value, props: &Value) -> Pinned {
    let class_text = inputs["class_text"].as_str().unwrap();
    let class_doc: Value = serde_json::from_str(class_text).unwrap();
    load_pinned(
        props,
        inputs["evidence"].clone(),
        &inputs["lean"],
        class_doc,
        class_text,
        &inputs["frozen"],
    )
    .expect("pinned")
}

fn policy(inputs: &Value) -> BTreeSet<String> {
    inputs["policy"]
        .as_array()
        .unwrap()
        .iter()
        .map(|v| v.as_str().unwrap().to_owned())
        .collect()
}

fn hooks_for(spec: &Value) -> Hooks {
    let mut hooks = Hooks::default();
    if spec.get("explore_skip_first").is_some() {
        hooks.explore_skip_first = true;
    }
    if spec.get("wrong_lift").is_some() {
        hooks.wrong_lift = true;
    }
    if spec.get("defaulting_restrict").is_some() {
        hooks.defaulting_restrict = true;
    }
    match spec.get("carrier_down").and_then(Value::as_str) {
        Some("shifted") => hooks.carrier_down = vec![("forget".into(), 1, 2, DownKind::Shifted)],
        Some("partial") => {
            hooks.carrier_down = vec![
                ("forget".into(), 1, 2, DownKind::Partial(1)),
                ("partial2".into(), 2, 3, DownKind::Partial(2)),
            ]
        }
        Some("partial_forget") => {
            hooks.carrier_down = vec![("forget".into(), 1, 2, DownKind::Partial(1))]
        }
        _ => {}
    }
    hooks
}

fn outcome(result: &LadderResult, expected: &Value) -> Value {
    let mut wire = result.to_wire();
    wire["drift"] = json!(drift(result, expected).unwrap());
    wire["verdicts"] = verdicts(result);
    wire
}

#[test]
fn every_golden_case_matches_the_python_certifier() {
    let g = golden();
    let inputs = &g["inputs"];
    let cases = g["cases"].as_array().unwrap();
    assert!(cases.len() >= 30);
    for case in cases {
        let name = case["name"].as_str().unwrap();
        let props = &case["proposals"];
        let pinned = pinned_for(inputs, props);
        let result =
            certify_ladder_with(props, &pinned, &policy(inputs), &hooks_for(&case["hooks"]))
                .unwrap_or_else(|e| panic!("{name}: {e}"));
        let got = outcome(&result, &inputs["expected"]);
        assert_eq!(got["drift"], case["outcome"]["drift"], "{name}: drift");
        assert_eq!(got["depth"], case["outcome"]["depth"], "{name}: depth");
        if case["outcome"].get("steps").is_some() {
            assert_eq!(got, case["outcome"], "{name}: full outcome");
        }
        assert_eq!(
            pyjson::digest_of(&got).unwrap(),
            case["outcome_sha256"].as_str().unwrap(),
            "{name}: digest"
        );
    }
}

#[test]
fn the_record_verdicts_and_census() {
    let g = golden();
    let inputs = &g["inputs"];
    let props = &g["cases"][0]["proposals"];
    let pinned = pinned_for(inputs, props);
    assert_eq!(
        census_agrees(&pinned, &pinned.evidence).unwrap(),
        g["census_agrees"].as_bool().unwrap()
    );
    let result = certify_ladder(props, &pinned, &policy(inputs)).unwrap();
    assert!(drift(&result, &inputs["expected"]).unwrap().is_empty());
    assert_eq!(result.depth, 0);
    assert!(result.chain.passed);
    assert_eq!(result.steps[0].failed(), vec!["RR-NON-DESCENT"]);
    assert_eq!(
        result.steps[1].failed(),
        vec!["RR-ROLLBACK", "RR-NON-DESCENT"]
    );
    assert!(result.diagnostics.iter().all(StepResult::licensed));
    let mut skipped = props.clone();
    skipped["steps"][0]["target"] = json!("rung2");
    let r = certify_step(
        &skipped,
        0,
        &pinned_for(inputs, &skipped),
        &policy(inputs),
        "carrier",
    )
    .unwrap();
    assert!(r.failed().contains(&"NOT_MINIMAL_OVER_A_CLASS".to_owned()));
    let mut moved = props.clone();
    moved["steps"][1]["source"] = json!("rung0");
    assert!(!chain(&moved, &pinned_for(inputs, &moved)).unwrap().passed);
}

#[test]
fn a_misregistered_class_is_refused() {
    let g = golden();
    let inputs = &g["inputs"];
    let props = &g["cases"][0]["proposals"];
    let text = inputs["class_text"]
        .as_str()
        .unwrap()
        .replace("strictly shorter", "shorter");
    let doc: Value = serde_json::from_str(&text).unwrap();
    let pinned = load_pinned(
        props,
        inputs["evidence"].clone(),
        &inputs["lean"],
        doc,
        &text,
        &inputs["frozen"],
    )
    .unwrap();
    let rows = drift(
        &certify_ladder(props, &pinned, &policy(inputs)).unwrap(),
        &inputs["expected"],
    )
    .unwrap();
    assert!(!rows.is_empty());
    assert!(rows
        .iter()
        .all(|r| r.ends_with("(CLASS_NOT_PREREGISTERED)")));
}

#[test]
fn pointer_and_shape_refusals() {
    assert_eq!(
        pointer(&json!({"a": [1]}), &json!(["a", 3]))
            .unwrap_err()
            .code(),
        "POINTER"
    );
    assert_eq!(ints(&json!([1, true])).unwrap_err().code(), "NOT_A_TAPE");
    assert_eq!(list(&json!({"a": 1})).unwrap_err().code(), "NOT_A_LIST");
    assert_eq!(
        pointer(&json!({"a": [1, {"b": 2}]}), &json!(["a", 1, "b"])).unwrap(),
        &json!(2)
    );
}

#[test]
fn drift_names_depth_and_missing_rows() {
    let g = golden();
    let inputs = &g["inputs"];
    let props = &g["cases"][0]["proposals"];
    let result = certify_ladder(props, &pinned_for(inputs, props), &policy(inputs)).unwrap();
    let mut exp = inputs["expected"].clone();
    exp["depth"] = json!(1);
    exp["steps"].as_object_mut().unwrap().remove("step1");
    let rows = drift(&result, &exp).unwrap();
    assert!(
        rows.iter().any(|r| r.contains("depth")) && rows.iter().any(|r| r.contains("steps:step1:"))
    );
}
