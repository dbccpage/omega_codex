//! Woland v009 exact four-move tower, preserved in v013.
use crate::{demand, exact, success};
use serde_json::{json, Value};



pub fn tower(body: &Value) -> Result<Value, String> {
    let map = body.as_object().ok_or("body must be an object")?;
    exact(map, &["op", "move", "change", "s", "d", "b"])?;
    let op = map["op"].as_str().ok_or("op must be a string")?;
    if op != "move" {
        return Err(format!("unknown op: {op}"));
    }
    let requested = map["move"].as_str().ok_or("move must be a string")?;
    if !matches!(requested, "discharge" | "build" | "enlarge" | "refuse") {
        return Err("UNKNOWN_MOVE".into());
    }
    let actual = match map["change"].as_str() {
        Some("none") => requested,
        Some("xrx") => "refuse",
        _ => return Err("UNKNOWN_CHANGE".into()),
    };
    let s = demand::parse(&map["s"])?;
    let d = demand::parse(&map["d"])?;
    let b = demand::parse(&map["b"])?;
    let write = matches!(actual, "discharge" | "build");
    let next = if write {
        let rational = ["s", "d", "b"].iter().any(|key| map[*key].is_object());
        demand::encode(&(s - d + b), rational)?
    } else {
        map["s"].clone()
    };
    Ok(success(
        json!({"requested_move":requested, "move":actual, "change":map["change"],
        "s":map["s"],"d":map["d"],"b":map["b"],"demand":next,"demand_step_written":write}),
    ))
}

