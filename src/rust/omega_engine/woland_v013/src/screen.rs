//! Negative selection for antibody candidates. A kept row stays `CANDIDATE`.

use serde_json::{json, Value};

use crate::canon::{canon_sha256, canonicalize};
use crate::pattern::regex_find;
use crate::validate::{exact, object, req_str};

const EXCERPT_MAX: usize = 400;

pub fn screen(body: &Value) -> Result<Value, String> {
    let map = object(body)?;
    exact(map, &["antibodies", "clean_panel"])?;
    let antibodies = match map.get("antibodies") {
        Some(Value::Array(items)) => items,
        _ => return Err("property antibodies must be an array".to_string()),
    };
    let panel = match map.get("clean_panel") {
        Some(Value::Array(items)) => items,
        _ => return Err("property clean_panel must be an array".to_string()),
    };
    let mut rows = Vec::new();
    for antibody in antibodies {
        rows.push(screen_one(antibody, panel)?);
    }
    Ok(json!({"ok": true, "antibodies": rows}))
}

fn screen_one(value: &Value, panel: &[Value]) -> Result<Value, String> {
    let map = object(value)?;
    let allowed = if map.contains_key("antibody_id") {
        [
            "antibody_id",
            "trigger",
            "failing_witness",
            "benign_control",
            "status",
            "drop_reason",
        ]
        .as_slice()
    } else {
        [
            "trigger",
            "failing_witness",
            "benign_control",
            "status",
            "drop_reason",
        ]
        .as_slice()
    };
    exact(map, allowed)?;
    let trigger = match map.get("trigger") {
        Some(value) => value.clone(),
        None => return Err("missing property: trigger".to_string()),
    };
    let trigger_map = object(&trigger)?;
    let kind = req_str(trigger_map, "kind")?;
    match kind {
        "regex" => {
            exact(trigger_map, &["kind", "pattern"])?;
            if req_str(trigger_map, "pattern")?.is_empty() {
                return Err("regex pattern must be non-empty".to_string());
            }
        }
        "field_equals" => {
            exact(trigger_map, &["kind", "field", "value"])?;
            if req_str(trigger_map, "field")?.is_empty() {
                return Err("field_equals field must be non-empty".to_string());
            }
            req_str(trigger_map, "value")?;
        }
        _ => return Err(format!("refused trigger kind: {kind}")),
    }
    let witness = match map.get("failing_witness") {
        Some(value) => value,
        None => return Err("missing property: failing_witness".to_string()),
    };
    let witness_map = object(witness)?;
    exact(witness_map, &["trace_id", "excerpt"])?;
    let trace_id = req_str(witness_map, "trace_id")?.to_string();
    if trace_id.is_empty() {
        return Err("trace_id must be a non-empty string".to_string());
    }
    let excerpt = req_str(witness_map, "excerpt")?;
    if excerpt.chars().count() > EXCERPT_MAX {
        return Err("excerpt longer than 400 characters".to_string());
    }
    if excerpt_has_key_material(excerpt) {
        return Err("excerpt contains key material".to_string());
    }
    let benign = match map.get("benign_control") {
        Some(value) => value.clone(),
        None => return Err("missing property: benign_control".to_string()),
    };
    if !benign.is_object() {
        return Err("benign_control must be an object".to_string());
    }
    let status = req_str(map, "status")?;
    if status != "CANDIDATE" {
        return Err("status must be CANDIDATE".to_string());
    }
    let id_body = json!({"trace_id": trace_id, "trigger": trigger});
    let (_canonical, digest) = canon_sha256(&id_body)?;
    let antibody_id = format!("ab_{digest}");
    if let Some(given) = map.get("antibody_id") {
        match given {
            Value::String(text) if text == &antibody_id => {}
            Value::String(_) => return Err("antibody_id does not match canon".to_string()),
            _ => return Err("property antibody_id must be a string".to_string()),
        }
    }
    let drop_reason = match first_match(&trigger, &benign, panel)? {
        Some(reason) => Value::String(reason),
        None => Value::Null,
    };
    Ok(json!({
        "antibody_id": antibody_id,
        "trigger": trigger,
        "failing_witness": {"trace_id": trace_id, "excerpt": excerpt},
        "benign_control": benign,
        "status": "CANDIDATE",
        "drop_reason": drop_reason,
    }))
}

fn first_match(trigger: &Value, benign: &Value, panel: &[Value]) -> Result<Option<String>, String> {
    if fires(trigger, benign)? {
        return Ok(Some("matched benign_control".to_string()));
    }
    for (index, row) in panel.iter().enumerate() {
        if fires(trigger, row)? {
            return Ok(Some(format!("matched clean_panel[{index}]")));
        }
    }
    Ok(None)
}

fn fires(trigger: &Value, target: &Value) -> Result<bool, String> {
    let map = object(trigger)?;
    match req_str(map, "kind")? {
        "regex" => {
            let pattern = req_str(map, "pattern")?;
            let text = canonicalize(target)?;
            match regex_find(pattern, &text) {
                Ok(hit) => Ok(hit),
                Err(err) => Err(err),
            }
        }
        "field_equals" => {
            let field = req_str(map, "field")?;
            let expected = req_str(map, "value")?;
            Ok(field_equals(target, field, expected)?)
        }
        other => Err(format!("refused trigger kind: {other}")),
    }
}

fn field_equals(target: &Value, field: &str, expected: &str) -> Result<bool, String> {
    let Some(map) = target.as_object() else {
        return Ok(false);
    };
    let Some(got) = map.get(field) else {
        return Ok(false);
    };
    if let Value::String(text) = got {
        return Ok(text == expected);
    }
    Ok(canonicalize(got)? == expected)
}

fn excerpt_has_key_material(excerpt: &str) -> bool {
    let lower = excerpt.to_ascii_lowercase();
    lower.contains("api_key") || lower.contains("bearer ") || lower.contains("sk-")
}
