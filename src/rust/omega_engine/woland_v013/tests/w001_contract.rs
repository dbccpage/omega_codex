//! W-001 contract on `dispatch_profile(Profile::V001)`.
//! AuthorityEffect: None.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

const STAGES: &[&str] = &[
    "INTAKE",
    "PROPOSE",
    "CHECK",
    "CRITIQUE",
    "INTEGRATE",
    "MINE",
    "SEAL",
];

const COLOURS: &[&str] = &[
    "Proof",
    "Code",
    "Audit",
    "Receipt",
    "Prompt",
    "Claim",
    "Counterexample",
];

fn v001(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V001, cmd, body)
}

fn trace(id: &str, stages: &[&str], inputs: &[&str], output: &str, passed: bool) -> Value {
    json!({
        "stage_sequence": stages,
        "input_colours": inputs,
        "output_colour": output,
        "arity": inputs.len() as i64,
        "trace_id": id,
        "check_passed": passed,
    })
}

fn construct(colour: &str) -> Value {
    json!({
        "seat": "Construct",
        "colour": colour,
        "trace_id": format!("tr-{colour}"),
        "candidate_text": "candidate",
        "route_or_gap": "gap",
        "breaks_d4": "d4 note",
        "breaks_d5": "d5 note",
        "projection_only": false,
        "moment_only": false,
        "welch_k": "unset",
        "claim_bound": "bound"
    })
}

fn receipt_body(authority: &str) -> Value {
    json!({
        "status": "sealed",
        "command": "woland_v001 dry-run",
        "git_rev": "abc",
        "input_sha256": "ab".repeat(32),
        "models": {"requested": [], "returned": []},
        "calls": 0,
        "cost_usd": 0,
        "operads_found": 1,
        "antibodies_kept": 0,
        "antibodies_dropped": 0,
        "authority_effect": authority,
        "authorized_by": null
    })
}

#[test]
fn traces_only_body_returns_the_seven_stage_names() {
    let body = json!({
        "traces": [trace("tr-seven", STAGES, &["Prompt"], "Audit", true)]
    });
    let keys: Vec<&str> = body.as_object().unwrap().keys().map(String::as_str).collect();
    assert_eq!(keys, ["traces"]);

    let reply = v001("mine-operads", &body).expect("traces-only body");
    assert_eq!(reply["ok"], true);
    let sequence: Vec<&str> = reply["operads"][0]["stage_sequence"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item.as_str().unwrap())
        .collect();
    assert_eq!(sequence, STAGES);

    let empty = v001("mine-operads", &json!({"traces": []})).unwrap();
    assert_eq!(empty, json!({"ok": true, "operads": []}));

    assert_eq!(
        v001("mine-operads", &json!({})).unwrap_err(),
        "missing property: traces"
    );
    assert_eq!(
        v001(
            "mine-operads",
            &json!({"traces": [trace("tr-extra", STAGES, &["Prompt"], "Audit", true)], "notes": ""})
        )
        .unwrap_err(),
        "extra property: notes"
    );
    assert_eq!(
        v001(
            "mine-operads",
            &json!({"traces": [trace("tr-near-stage", &["INTAKE", "intake"], &["Prompt"], "Audit", true)]})
        )
        .unwrap_err(),
        "undeclared stage: intake"
    );
}

#[test]
fn near_miss_refuses_prompt_template_id() {
    let traces = json!([trace("tr-near", STAGES, &["Prompt"], "Audit", true)]);
    let accepted = v001("mine-operads", &json!({"traces": traces.clone()})).unwrap();
    assert_eq!(accepted["ok"], true);

    let on_body = json!({
        "traces": traces,
        "prompt_template_id": "operad_compressed"
    });
    assert_eq!(
        v001("mine-operads", &on_body).unwrap_err(),
        "extra property: prompt_template_id"
    );

    let mut on_trace = trace("tr-near-field", &["INTAKE"], &["Prompt"], "Audit", true);
    on_trace["prompt_template_id"] = json!("operad_compressed");
    assert_eq!(
        v001("mine-operads", &json!({"traces": [on_trace]})).unwrap_err(),
        "extra property: prompt_template_id"
    );
}

#[test]
fn seven_response_colours_stay_distinct() {
    let mut seen = Vec::new();
    for colour in COLOURS {
        let reply = v001("validate", &construct(colour)).unwrap_or_else(|err| {
            panic!("colour {colour} refused: {err}")
        });
        assert_eq!(reply["ok"], true);
        assert_eq!(reply["valid"], true);
        assert!(!seen.contains(colour), "duplicate colour {colour}");
        seen.push(*colour);
    }
    assert_eq!(seen.len(), 7);

    let together = v001(
        "mine-operads",
        &json!({"traces": [trace("tr-colours", &["INTAKE"], COLOURS, "Audit", true)]}),
    )
    .unwrap();
    let returned: Vec<&str> = together["operads"][0]["input_colours"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item.as_str().unwrap())
        .collect();
    assert_eq!(returned, COLOURS);
    let mut unique = returned.clone();
    unique.sort_unstable();
    unique.dedup();
    assert_eq!(unique.len(), 7);

    let split: Vec<Value> = COLOURS
        .iter()
        .enumerate()
        .map(|(index, colour)| {
            trace(
                &format!("tr-out-{index}"),
                &["SEAL"],
                &["Prompt"],
                colour,
                true,
            )
        })
        .collect();
    let mined = v001("mine-operads", &json!({"traces": split})).unwrap();
    let operads = mined["operads"].as_array().unwrap();
    assert_eq!(operads.len(), 7);
    let mut ids: Vec<&str> = operads
        .iter()
        .map(|row| row["operad_id"].as_str().unwrap())
        .collect();
    ids.sort_unstable();
    ids.dedup();
    assert_eq!(ids.len(), 7, "response colours collapsed to one operad id");
    let outputs: Vec<&str> = operads
        .iter()
        .map(|row| row["output_colour"].as_str().unwrap())
        .collect();
    for colour in COLOURS {
        assert!(outputs.contains(colour), "missing output colour {colour}");
    }

    assert_eq!(
        v001(
            "mine-operads",
            &json!({"traces": [trace("tr-c10", &["INTAKE"], &["C_10"], "Audit", true)]})
        )
        .unwrap_err(),
        "undeclared colour: C_10"
    );
    assert_eq!(
        v001("validate", &construct("C_10")).unwrap_err(),
        "undeclared colour: C_10"
    );
}

#[test]
fn authority_effect_stays_none() {
    let sealed = v001("receipt", &receipt_body("None")).unwrap();
    assert_eq!(sealed["ok"], true);
    assert_eq!(sealed["receipt"]["authority_effect"], "None");
    assert!(sealed["receipt"]["authorized_by"].is_null());

    assert_eq!(
        v001("receipt", &receipt_body("Grant")).unwrap_err(),
        "authority_effect must be None"
    );
    assert_eq!(
        v001("receipt", &receipt_body("none")).unwrap_err(),
        "authority_effect must be None"
    );
}
