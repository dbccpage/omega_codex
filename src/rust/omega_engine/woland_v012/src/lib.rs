//! Read-only lookup in one pinned PFP catalog.
#![forbid(unsafe_code)]

mod catalog;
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
        "cross_version_mining_equivalence": false, "next_w_1": "OPEN",
        "stage_executed": false, "seat_dispatched": false, "mode_executed": false
    })
}

const ROOT: &str = "omega_engine_pfp/infrastructure/yaml";
const REVISION: &str = "9bd9ef0881e2b54fc9e1cd63a1c93159479fa78e";

fn source(dir: &str, file: &str, blob: &str, index: &str, index_blob: &str) -> Value {
    json!({"repository":"dbccpage/anomalon", "revision":REVISION,
           "path":format!("{ROOT}/{dir}/{file}"), "blob":blob,
           "index_path":format!("{ROOT}/{dir}/{index}"), "index_blob":index_blob})
}

pub fn dispatch(cmd: &str, body: &Value) -> Result<Value, String> {
    if cmd != "catalog" {
        return Err(format!("unknown command: {cmd}"));
    }
    let map = body.as_object().ok_or("expected an object")?;
    let kind = map
        .get("kind")
        .ok_or("missing property: kind")?
        .as_str()
        .ok_or("property kind must be a string")?;
    let row = match kind {
        "stage" => {
            exact(map, &["kind", "file"])?;
            let file = map["file"]
                .as_str()
                .ok_or("property file must be a string")?;
            let stage = catalog::STAGES
                .iter()
                .find(|stage| stage.file == file)
                .ok_or("unknown PFP stage file")?;
            json!({"kind":"stage", "id":stage.id, "file":file, "requires":stage.requires,
                   "executor":stage.executor, "seat_label":stage.seat,
                   "source":source("stages", file, stage.blob, "README.md", "aa872397b8f8fdf13a4a309cb8b282204cad0491")})
        }
        "mode" => {
            exact(map, &["kind", "id"])?;
            let number = map["id"]
                .as_number()
                .filter(|n| !n.is_f64())
                .ok_or("property id must be an integer")?;
            let id = number.as_u64().ok_or("unknown PFP mode id")?;
            let &(_, file, blob) = catalog::MODES
                .iter()
                .find(|entry| entry.0 == id)
                .ok_or("unknown PFP mode id")?;
            json!({"kind":"mode", "id":id, "file":file,
                   "source":source("modes", file, blob, "modes_manifest.yaml", "22f8b4f2779af0668e1dd5b3a52d76165902bc3f")})
        }
        _ => return Err("unknown catalog kind".into()),
    };
    Ok(success(row))
}

#[cfg(test)]
mod tests;
