//! Ported v011 tests, run against the v011 compatibility profile.
use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};
fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V011, cmd, body)
}

fn mine(body: Value) -> Result<Value, String> {
    dispatch("mine-operads", &body)
}

fn trace(id: &str, passed: bool) -> Value {
    json!({"trace_id": id, "stage_sequence": ["INTAKE", "CHECK"], "input_colours": ["Prompt"],
           "output_colour": "Audit", "arity": 1, "check_passed": passed})
}

#[test]
fn missing_or_unknown_template_fails_before_trace_parsing() {
    assert_eq!(
        mine(json!({"traces": [null], "extra": 1})).unwrap_err(),
        "missing property: prompt_template_id"
    );
    for id in [
        "",
        "OPERAD_COMPRESSED",
        "operad_compressed ",
        "template_operad_compressed.yaml",
    ] {
        assert_eq!(
            mine(json!({"prompt_template_id": id, "traces": [null]})).unwrap_err(),
            "unknown prompt_template_id"
        );
    }
}

#[test]
fn exact_keys_and_types() {
    assert_eq!(mine(json!(null)).unwrap_err(), "expected an object");
    assert_eq!(
        mine(json!({"prompt_template_id":"single_slot", "x":0})).unwrap_err(),
        "missing property: traces"
    );
    assert_eq!(
        mine(json!({"prompt_template_id":"single_slot", "traces":[], "x":0})).unwrap_err(),
        "extra property: x"
    );
    for id in [json!(null), json!(1), json!(true), json!({}), json!([])] {
        assert_eq!(
            mine(json!({"prompt_template_id":id, "traces":[]})).unwrap_err(),
            "property prompt_template_id must be a string"
        );
    }
}

#[test]
fn reports_the_declared_template_and_groups_fresh_traces() {
    let traces = json!([trace("fresh-α", true), trace("fresh-β", false)]);
    let reply = mine(json!({"traces":traces,"prompt_template_id":"operad_compressed"})).unwrap();
    let old = woland_v013::mine::mine_operads(&json!({"traces":traces})).unwrap();
    assert_eq!(reply["row"]["operads"], old["operads"]);
    assert_eq!(
        reply["row"]["operads"][0]["trace_ids"],
        json!(["fresh-α", "fresh-β"])
    );
    assert_eq!(reply["row"]["operads"][0]["outcome_count"], 1);
    assert_eq!(reply["row"]["prompt_template_id"], "operad_compressed");
    assert_eq!(
        reply["row"]["source"]["blob"],
        "00a996b225cbb41515d0fbee959a33b2adc91313"
    );
    assert_eq!(reply["prompt_template_loaded"], false);
    assert_eq!(reply["historical_rows_updated"], false);
}

#[test]
fn finite_qm_uses_its_header_id_and_distinct_source_path() {
    let id = "omega.pfp.finite-qm.prompt-template.v2";
    let row = &mine(json!({"traces":[],"prompt_template_id":id})).unwrap()["row"];
    assert_eq!(row["prompt_template_id"], id);
    assert_eq!(
        row["source"]["path"],
        "omega_engine_pfp/infrastructure/yaml/prompts/finite_qm/prompt_template.yaml"
    );
    assert_eq!(row["operads"], json!([]));
}

#[test]
fn permitted_template_preserves_miner_rejections_and_older_api() {
    let mut bad = trace("bad", true);
    bad["arity"] = json!(1.0);
    assert_eq!(
        mine(json!({"prompt_template_id":"typed_contract","traces":[trace("good",true),bad]}))
            .unwrap_err(),
        "float in hashed field"
    );
    let new_body = json!({"traces":[], "prompt_template_id":"single_slot"});
    assert_eq!(
        dispatch_profile(Profile::V001, "mine-operads", &new_body).unwrap_err(),
        "extra property: prompt_template_id"
    );
    assert_eq!(
        dispatch("render", &new_body).unwrap_err(),
        "unknown command: render"
    );
}
