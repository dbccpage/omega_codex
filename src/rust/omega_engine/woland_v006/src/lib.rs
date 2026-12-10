#![forbid(unsafe_code)]

mod compiler;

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

struct CompilerResult {
    exit: Option<i32>,
    stdout_empty: bool,
    stderr_empty: bool,
}

fn check_with(
    body: &Value,
    run: impl FnOnce(&str) -> Result<CompilerResult, String>,
) -> Result<Value, String> {
    let map = body.as_object().ok_or("body must be an object")?;
    exact(map, &["op", "snippet"])?;
    let op = map["op"].as_str().ok_or("op must be a string")?;
    if op != "check" {
        return Err(format!("unknown op: {op}"));
    }
    let snippet = map["snippet"]
        .as_str()
        .ok_or("property snippet must be a string")?;
    compiler::validate(snippet)?;
    let result = run(snippet)?;
    let exit = result.exit.ok_or("LEAN_EXIT_MISSING")?;
    Ok(success(
        json!({"snippet":snippet,"exit":exit,"stdout_empty":result.stdout_empty,"stderr_empty":result.stderr_empty}),
    ))
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "lean" {
        return Err(format!("unknown command: {cmd}"));
    }
    check_with(body, compiler::run)
}

#[cfg(test)]
mod tests;
