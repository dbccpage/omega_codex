//! Woland v008 ordered Teamwork seat binding, preserved in v013.
use crate::{exact, roster, success};
use serde_json::{json, Value};



pub fn roster_bind(body: &Value) -> Result<Value, String> {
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

