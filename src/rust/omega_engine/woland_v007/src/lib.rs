#![forbid(unsafe_code)]

use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};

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

enum Outcome {
    Refused,
    Replay(String),
}

impl Outcome {
    fn row(self, candidate: &Value) -> Value {
        match self {
            Self::Refused => {
                json!({"candidate":candidate,"refusal":"CANDIDATE_REFUSED","replay_id":null})
            }
            Self::Replay(id) => json!({"candidate":candidate,"refusal":null,"replay_id":id}),
        }
    }
}

fn integers_only(value: &Value) -> bool {
    match value {
        Value::Number(n) => !n.as_str().contains(['.', 'e', 'E']),
        Value::Object(fields) => fields.values().all(integers_only),
        Value::Array(items) => items.iter().all(integers_only),
        _ => true,
    }
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "symbol" {
        return Err(format!("unknown command: {cmd}"));
    }
    let map = body.as_object().ok_or("body must be an object")?;
    exact(map, &["op", "candidate"])?;
    let op = map["op"].as_str().ok_or("op must be a string")?;
    if op != "dry_run" {
        return Err(format!("unknown op: {op}"));
    }
    let candidate = &map["candidate"];
    let fields = candidate.as_object().ok_or("candidate must be an object")?;
    if fields.is_empty() {
        return Err("EMPTY_CANDIDATE".into());
    }
    if !integers_only(candidate) {
        return Err("FLOAT_REFUSED".into());
    }
    let outcome = if fields.get("disposition").and_then(Value::as_str) == Some("refuse") {
        Outcome::Refused
    } else {
        // With preserve_order disabled, serde_json's object maps are key-sorted.
        let bytes = serde_json::to_vec(candidate).map_err(|e| e.to_string())?;
        let mut digest = Sha256::new();
        digest.update(b"woland-v007-replay\n");
        digest.update(bytes);
        digest.update(b"\n");
        Outcome::Replay(format!("op_{:x}", digest.finalize()))
    };
    Ok(success(outcome.row(candidate)))
}

#[cfg(test)]
mod tests;
