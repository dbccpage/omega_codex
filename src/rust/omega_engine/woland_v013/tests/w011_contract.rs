//! W-011 contract on `dispatch_profile(Profile::V011, "mine-operads", ...)`.
//! A mine body carries `traces` and `prompt_template_id`.
//! The id is one of the twelve roadmap slugs, or
//! `omega.pfp.finite-qm.prompt-template.v2`.
//! A missing id, or any other string, is refused before an operad id is made.
//! This version does not send the template to a model.
//! AuthorityEffect stays None.

use serde_json::{json, Value};
use woland_v013::{dispatch_profile, Profile};

/// Twelve `templates/` slugs named in `roadmap_v004_v100.md`, in that order.
const SLUGS: [&str; 12] = [
    "operad_compressed",
    "operad_categorical",
    "p_star_family",
    "p_subprompt_family",
    "pfp_r0001",
    "pfp_t0001",
    "pfp_t0002",
    "pfp_t0003",
    "role_registry",
    "single_slot",
    "standard_base",
    "typed_contract",
];

const FINITE_QM: &str = "omega.pfp.finite-qm.prompt-template.v2";

fn mine(body: &Value) -> Result<Value, String> {
    dispatch_profile(Profile::V011, "mine-operads", body)
}

fn trace(id: &str, passed: bool) -> Value {
    json!({
        "trace_id": id,
        "stage_sequence": ["INTAKE", "CHECK"],
        "input_colours": ["Prompt"],
        "output_colour": "Audit",
        "arity": 1,
        "check_passed": passed
    })
}

fn assert_authority_none(value: &Value) {
    assert_eq!(value["authority_effect"], "None");
    assert!(value["authorized_by"].is_null());
}

fn assert_template_not_sent(value: &Value) {
    assert_eq!(value["model_called"], false);
    assert_eq!(value["prompt_template_loaded"], false);
}

fn assert_refused_before_operad_id(err: &str) {
    assert!(!err.contains("operad_id"), "{err}");
    assert!(!err.contains("op_"), "{err}");
}

fn operad_id_of(reply: &Value) -> String {
    let operads = reply["row"]["operads"].as_array().expect("operads");
    assert_eq!(operads.len(), 1);
    let id = operads[0]["operad_id"].as_str().expect("operad id");
    assert!(id.starts_with("op_"), "{id}");
    assert_eq!(id.len(), "op_".len() + 64, "{id}");
    assert!(id[3..].chars().all(|c| c.is_ascii_hexdigit()), "{id}");
    id.to_string()
}

#[test]
fn mine_body_carries_traces_and_each_named_template_id() {
    let traces = json!([trace("fresh-a", true), trace("fresh-b", false)]);
    let carried = json!({"traces": [], "prompt_template_id": SLUGS[0]});
    let mut keys: Vec<&str> = carried
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    keys.sort_unstable();
    assert_eq!(keys, ["prompt_template_id", "traces"]);

    let mut seen = Vec::new();
    let mut shared_id: Option<String> = None;
    for id in SLUGS.into_iter().chain(std::iter::once(FINITE_QM)) {
        assert!(!seen.contains(&id), "duplicate template id {id}");
        seen.push(id);
        let body = json!({"traces": traces.clone(), "prompt_template_id": id});
        let reply = mine(&body).unwrap_or_else(|err| panic!("template {id} refused: {err}"));
        assert_eq!(reply["ok"], true);
        assert_eq!(reply["row"]["prompt_template_id"], id);
        assert_authority_none(&reply);
        assert_template_not_sent(&reply);
        assert_eq!(
            reply["row"]["operads"][0]["trace_ids"],
            json!(["fresh-a", "fresh-b"])
        );
        assert_eq!(reply["row"]["operads"][0]["outcome_count"], 1);
        let made = operad_id_of(&reply);
        match &shared_id {
            None => shared_id = Some(made),
            Some(previous) => assert_eq!(previous, &made, "template {id} changed the operad id"),
        }
    }
    assert_eq!(seen.len(), 13);

    let empty = mine(&json!({"traces": [], "prompt_template_id": FINITE_QM})).unwrap();
    assert_eq!(empty["ok"], true);
    assert_eq!(empty["row"]["prompt_template_id"], FINITE_QM);
    assert_eq!(empty["row"]["operads"], json!([]));
    assert_authority_none(&empty);
    assert_template_not_sent(&empty);

    let missing_traces = mine(&json!({"prompt_template_id": "single_slot"})).unwrap_err();
    assert_eq!(missing_traces, "missing property: traces");
    assert_refused_before_operad_id(&missing_traces);

    let extra = mine(&json!({
        "traces": [null],
        "prompt_template_id": "single_slot",
        "render": true
    }))
    .unwrap_err();
    assert_eq!(extra, "extra property: render");
    assert_refused_before_operad_id(&extra);

    assert_eq!(
        dispatch_profile(Profile::V011, "render", &json!({})).unwrap_err(),
        "unknown command: render"
    );
}

#[test]
fn missing_or_other_string_is_refused_before_an_operad_id() {
    let traces = json!([trace("fresh-a", true)]);
    let accepted = mine(&json!({"traces": traces.clone(), "prompt_template_id": "operad_compressed"}))
        .expect("named slug");
    let made = operad_id_of(&accepted);
    assert!(made.starts_with("op_"));

    let missing = mine(&json!({"traces": traces.clone()})).unwrap_err();
    assert_eq!(missing, "missing property: prompt_template_id");
    assert_refused_before_operad_id(&missing);
    assert_ne!(missing, made);

    // Invalid traces would fail inside the miner. The id gate still wins.
    let missing_unparsed = mine(&json!({"traces": [null], "extra": 1})).unwrap_err();
    assert_eq!(missing_unparsed, "missing property: prompt_template_id");
    assert_refused_before_operad_id(&missing_unparsed);

    for id in [
        "",
        "OPERAD_COMPRESSED",
        "operad_compressed ",
        "template_operad_compressed.yaml",
        "operad_catalog",
        "omega.pfp.finite-qm.prompt-template.v1",
        "prompts/finite_qm/prompt_template.yaml",
        "omega.pfp.finite-qm.prompt-template.v2 ",
    ] {
        let unparsed = mine(&json!({"prompt_template_id": id, "traces": [null]})).unwrap_err();
        assert_eq!(unparsed, "unknown prompt_template_id", "{id}");
        assert_refused_before_operad_id(&unparsed);
        let parsed = mine(&json!({"prompt_template_id": id, "traces": traces.clone()})).unwrap_err();
        assert_eq!(parsed, "unknown prompt_template_id", "{id}");
        assert_refused_before_operad_id(&parsed);
        assert_ne!(parsed, made);
    }

    let not_a_string = mine(&json!({"prompt_template_id": 1, "traces": [null]})).unwrap_err();
    assert_eq!(not_a_string, "property prompt_template_id must be a string");
    assert_refused_before_operad_id(&not_a_string);
}
