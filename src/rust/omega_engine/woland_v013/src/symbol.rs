//! Woland v007 symbol dry run, preserved in v013.

use crate::{exact, success};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};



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

pub fn symbol(body: &Value) -> Result<Value, String> {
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

