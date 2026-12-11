use crate::{exact, success};
use serde_json::{json, Map, Value};
use sha2::{Digest, Sha256};
use std::collections::BTreeSet;
use std::fs::{self, OpenOptions};
use std::io::{ErrorKind, Write};
use std::path::Path;

#[derive(Default)]
struct Store {
    ids: BTreeSet<String>,
    edges: usize,
}

fn string<'a>(map: &'a Map<String, Value>, key: &str) -> Result<&'a str, String> {
    map[key]
        .as_str()
        .ok_or_else(|| format!("property {key} must be a string"))
}

fn genome_id(text: &str) -> String {
    let mut digest = Sha256::new();
    digest.update(b"woland-v005-genome\n");
    digest.update(text.as_bytes());
    digest.update(b"\n");
    format!("op_{:x}", digest.finalize())
}

impl Store {
    fn existing<'a>(&self, map: &'a Map<String, Value>, key: &str) -> Result<&'a str, String> {
        let id = string(map, key)?;
        if !self.ids.contains(id) {
            return Err("UNKNOWN_GENOME".into());
        }
        Ok(id)
    }

    fn apply(&mut self, body: &Value) -> Result<(Value, bool), String> {
        let map = body.as_object().ok_or("body must be an object")?;
        let op = map
            .get("op")
            .ok_or("missing property: op")?
            .as_str()
            .ok_or("op must be a string")?;
        let mut changed = true;
        let row = match op {
            "record" => {
                exact(map, &["op", "text"])?;
                let text = string(map, "text")?;
                if text.is_empty() {
                    return Err("EMPTY_GENOME".into());
                }
                let id = genome_id(text);
                changed = self.ids.insert(id.clone());
                json!({"op":"record", "text":text, "genome_id":id})
            }
            "edge" => {
                exact(map, &["op", "from", "to"])?;
                let from = self.existing(map, "from")?;
                let to = self.existing(map, "to")?;
                if from == to {
                    return Err("SELF_EDGE".into());
                }
                self.edges = self.edges.checked_add(1).ok_or("edge count overflow")?;
                json!({"op":"edge", "from":from, "to":to})
            }
            "precedent" => {
                exact(map, &["op", "genome_id", "citation", "weight"])?;
                let id = self.existing(map, "genome_id")?;
                let citation = string(map, "citation")?;
                let weight = map["weight"].as_object().ok_or("ZERO_WEIGHT_REQUIRED")?;
                exact(weight, &["numerator", "denominator"])?;
                if weight["numerator"].as_i64() != Some(0)
                    || weight["denominator"].as_i64() != Some(1)
                {
                    return Err("ZERO_WEIGHT_REQUIRED".into());
                }
                json!({"op":"precedent", "genome_id":id, "citation":citation, "weight":weight})
            }
            other => return Err(format!("unknown op: {other}")),
        };
        let mut response = success(row);
        response["causal_edge_count"] = json!(self.edges);
        Ok((response, changed))
    }
}

pub(super) fn run(body: &Value) -> Result<Value, String> {
    let io_error = |error: std::io::Error| format!("genome store: {error}");
    let lock = OpenOptions::new()
        .create(true)
        .truncate(false)
        .read(true)
        .write(true)
        .open(".woland-v005.lock")
        .map_err(io_error)?;
    lock.lock().map_err(io_error)?;
    let path = Path::new(".woland-v005.json");
    let mut events: Vec<Value> = match fs::read(path) {
        Ok(bytes) => serde_json::from_slice(&bytes).map_err(|_| "invalid genome store")?,
        Err(error) if error.kind() == ErrorKind::NotFound => Vec::new(),
        Err(error) => return Err(io_error(error)),
    };
    let mut store = Store::default();
    for event in &events {
        store.apply(event).map_err(|_| "invalid genome store")?;
    }
    let (response, changed) = store.apply(body)?;
    if changed {
        events.push(body.clone());
        let bytes = serde_json::to_vec(&events).map_err(|e| e.to_string())?;
        let pending = Path::new(".woland-v005.pending");
        let mut file = fs::File::create(pending).map_err(io_error)?;
        file.write_all(&bytes)
            .and_then(|()| file.sync_all())
            .map_err(io_error)?;
        drop(file);
        fs::rename(pending, path).map_err(io_error)?;
    }
    Ok(response)
}
