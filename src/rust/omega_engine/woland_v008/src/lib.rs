#![forbid(unsafe_code)]

mod roster;
use serde_json::{json, Map, Value};

fn exact(map: &Map<String, Value>, keys: &[&str]) -> Result<(), String> {
    for key in keys {
        if !map.contains_key(*key) {
            return Err(format!("missing property: {key}"));
        }
    }
    for key in map.keys() {
        if !keys.contains(&key.as_str()) {
            return Err(format!("extra property: {key}"));
        }
    }
    Ok(())
}

fn success(row: Value) -> Value {
    json!({
        "ok": true, "row": row, "authority_effect": "None", "authorized_by": null,
        "historical_rows_updated": false, "socket_opened": false, "env_read": false,
        "prompt_template_loaded": false, "model_called": false,
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN"
    })
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "roster" {
        return Err(format!("unknown command: {cmd}"));
    }
    let map = body.as_object().ok_or("body must be an object")?;
    exact(map, &["op", "seats"])?;
    let op = map["op"].as_str().ok_or("op must be a string")?;
    if op != "bind" {
        return Err(format!("unknown op: {op}"));
    }
    let seats = map["seats"].as_array().ok_or("seats must be an array")?;
    if !seats
        .iter()
        .map(Value::as_str)
        .eq(roster::ACTIVE.into_iter().map(Some))
    {
        return Err("ROSTER_MISMATCH".into());
    }
    Ok(success(
        json!({"active":roster::ACTIVE,"inactive_labels":roster::INACTIVE,
                      "call_list":roster::ACTIVE}),
    ))
}

#[cfg(test)]
mod tests;
