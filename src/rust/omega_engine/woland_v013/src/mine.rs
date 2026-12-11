//! Group stage traces that share a composition key into operad records.

use serde_json::{json, Map, Value};

use crate::canon::canon_sha256;
use crate::validate::{exact, object, req_str, COLOURS};

const STAGES: &[&str] = &[
    "INTAKE",
    "PROPOSE",
    "CHECK",
    "CRITIQUE",
    "INTEGRATE",
    "MINE",
    "SEAL",
];

pub fn mine_operads(body: &Value) -> Result<Value, String> {
    let map = object(body)?;
    exact(map, &["traces"])?;
    let traces = match map.get("traces") {
        Some(Value::Array(items)) => items,
        _ => return Err("property traces must be an array".to_string()),
    };
    let parsed = traces
        .iter()
        .map(parse_trace)
        .collect::<Result<Vec<_>, _>>()?;
    let mut groups: Vec<Group> = Vec::new();
    for trace in parsed {
        if let Some(group) = groups.iter_mut().find(|group| group.key == trace.key) {
            group.trace_ids.push(trace.trace_id);
            if trace.check_passed {
                group.outcome_count += 1;
            }
        } else {
            groups.push(Group {
                key: trace.key,
                stage_sequence: trace.stage_sequence,
                input_colours: trace.input_colours,
                output_colour: trace.output_colour,
                arity: trace.arity,
                trace_ids: vec![trace.trace_id],
                outcome_count: if trace.check_passed { 1 } else { 0 },
            });
        }
    }
    let mut operads = Vec::new();
    for group in groups {
        let id_body = json!({
            "arity": group.arity,
            "input_colours": group.input_colours,
            "output_colour": group.output_colour,
            "stage_sequence": group.stage_sequence,
        });
        let (_canonical, digest) = canon_sha256(&id_body)?;
        operads.push(json!({
            "operad_id": format!("op_{digest}"),
            "input_colours": group.input_colours,
            "output_colour": group.output_colour,
            "arity": group.arity,
            "stage_sequence": group.stage_sequence,
            "trace_ids": group.trace_ids,
            "outcome_count": group.outcome_count,
            "residual_note": "",
        }));
    }
    Ok(json!({"ok": true, "operads": operads}))
}

struct Parsed {
    key: String,
    stage_sequence: Vec<String>,
    input_colours: Vec<String>,
    output_colour: String,
    arity: i64,
    trace_id: String,
    check_passed: bool,
}

struct Group {
    key: String,
    stage_sequence: Vec<String>,
    input_colours: Vec<String>,
    output_colour: String,
    arity: i64,
    trace_ids: Vec<String>,
    outcome_count: i64,
}

fn parse_trace(value: &Value) -> Result<Parsed, String> {
    let map = object(value)?;
    exact(
        map,
        &[
            "stage_sequence",
            "input_colours",
            "output_colour",
            "arity",
            "trace_id",
            "check_passed",
        ],
    )?;
    let stage_sequence = string_list(map, "stage_sequence")?;
    if stage_sequence.is_empty() {
        return Err("stage_sequence must be non-empty".to_string());
    }
    for stage in &stage_sequence {
        if !STAGES.contains(&stage.as_str()) {
            return Err(format!("undeclared stage: {stage}"));
        }
    }
    let input_colours = string_list(map, "input_colours")?;
    for colour in &input_colours {
        require_colour(colour)?;
    }
    let output_colour = req_str(map, "output_colour")?.to_string();
    require_colour(&output_colour)?;
    let arity = match map.get("arity") {
        Some(Value::Number(number)) if number.as_i64().is_some() && !number.is_f64() => {
            number.as_i64().unwrap()
        }
        Some(Value::Number(number)) if number.is_f64() => {
            return Err("float in hashed field".to_string())
        }
        _ => return Err("property arity must be an integer".to_string()),
    };
    if arity < 0 || arity as usize != input_colours.len() {
        return Err("arity must equal input_colours length".to_string());
    }
    let trace_id = req_str(map, "trace_id")?.to_string();
    if trace_id.is_empty() {
        return Err("trace_id must be a non-empty string".to_string());
    }
    let check_passed = match map.get("check_passed") {
        Some(Value::Bool(flag)) => *flag,
        Some(Value::Null) => false,
        _ => return Err("property check_passed must be a boolean or null".to_string()),
    };
    let key_body = json!({
        "arity": arity,
        "input_colours": input_colours,
        "output_colour": output_colour,
        "stage_sequence": stage_sequence,
    });
    let (key, _digest) = canon_sha256(&key_body)?;
    Ok(Parsed {
        key,
        stage_sequence,
        input_colours,
        output_colour,
        arity,
        trace_id,
        check_passed,
    })
}

fn require_colour(colour: &str) -> Result<(), String> {
    if COLOURS.contains(&colour) {
        Ok(())
    } else {
        Err(format!("undeclared colour: {colour}"))
    }
}

fn string_list(map: &Map<String, Value>, key: &str) -> Result<Vec<String>, String> {
    match map.get(key) {
        Some(Value::Array(items)) => items
            .iter()
            .enumerate()
            .map(|(index, item)| match item {
                Value::String(text) => Ok(text.clone()),
                _ => Err(format!("property {key}[{index}] must be a string")),
            })
            .collect(),
        _ => Err(format!("property {key} must be an array")),
    }
}
