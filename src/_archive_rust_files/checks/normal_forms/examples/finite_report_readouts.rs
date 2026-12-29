//! Replay finite-report certificates and their functional-dependency witnesses.
//! Position is the row identity; the enumerated source identifier can repeat.

use normal_forms::ir::{evaluate_nf_kernel_with, NFKernelSpec, Row};
use serde::Deserialize;
use serde_json::{json, Value};
use sha2::{Digest, Sha256};
use std::{collections::HashMap, error::Error, io};

const FORMAT: &str = "aleph.finite-report.readouts.v1";
const FIBER_SOURCE_BLOB: &str = "ce7b44d1e804525c3f876a6c86f32c249e65efc0";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Request {
    rows: Vec<(u64, u64)>,
    certificate: Vec<u64>,
    need: Vec<u64>,
}

fn last_occurrence_labels(rows: &[(u64, u64)]) -> Option<Vec<u64>> {
    let mut reports = HashMap::new();
    let mut backwards = HashMap::new();
    for &(source, value) in rows.iter().rev() {
        if reports.insert(source, value).is_some_and(|old| old != value) {
            return None;
        }
        let next = backwards.len() as u64;
        backwards.entry(value).or_insert(next);
    }
    let classes = backwards.len() as u64;
    Some(rows.iter().map(|&(_, value)| classes - 1 - backwards[&value]).collect())
}

fn obstructions(report: impl Iterator<Item = u64>, need: &[u64]) -> Vec<(String, String)> {
    let rows: Vec<Row> = report
        .zip(need)
        .enumerate()
        .map(|(i, (value, demand))| {
            Row::from_iter([
                ("position".into(), json!(i)),
                ("report".into(), json!(value)),
                ("need".into(), json!(demand)),
            ])
        })
        .collect();
    let mut spec = NFKernelSpec::new(
        FORMAT, "position", &["position"], &["report"], &["need"],
    );
    spec.require_support_floor = false;
    // Test the functional dependency on every pair, without asserting any extra distinctions.
    let receipt = evaluate_nf_kernel_with(&spec, &rows, Some(&[]), true);
    receipt
        .obstructed_collisions
        .into_iter()
        .map(|w| (w.left_id, w.right_id))
        .collect()
}

fn replay(input: Value) -> Value {
    let Ok(request) = serde_json::from_value::<Request>(input) else {
        return json!({"status": "InvalidInput"});
    };
    if request.need.len() != request.rows.len() {
        return json!({"status": "InvalidInput"});
    }
    let Some(labels) = last_occurrence_labels(&request.rows) else {
        return json!({"status": "InvalidInput"});
    };
    if labels != request.certificate {
        return json!({"status": "InvalidCertificate"});
    }
    let raw = obstructions(request.rows.iter().map(|&(_, value)| value), &request.need);
    let normalized = obstructions(labels.iter().copied(), &request.need);
    let statement = json!([FORMAT, FIBER_SOURCE_BLOB, request.rows, request.certificate, request.need]);
    let request_sha256 = format!("{:x}", Sha256::digest(statement.to_string().as_bytes()));
    json!({"status": "Verified", "request_sha256": request_sha256, "raw": raw, "normalized": normalized})
}

fn evaluate_packet(packet: Value) -> Value {
    let Some(fields) = packet.as_object() else {
        return json!({"status": "InvalidInput"});
    };
    if fields.keys().any(|key| key != "format" && key != "requests") {
        return json!({"status": "InvalidInput"});
    }
    match (fields.get("format"), fields.get("requests")) {
        (Some(Value::String(version)), _) if version != FORMAT => {
            json!({"status": "Unsupported"})
        }
        (Some(Value::String(_)), Some(Value::Array(requests))) => {
            let answers: Vec<_> = requests.iter().cloned().map(replay).collect();
            json!({"status": "Verified", "answers": answers})
        }
        _ => json!({"status": "InvalidInput"}),
    }
}

fn main() -> Result<(), Box<dyn Error>> {
    let result = match serde_json::from_reader(io::stdin().lock()) {
        Ok(packet) => evaluate_packet(packet),
        Err(_) => json!({"status": "InvalidInput"}),
    };
    serde_json::to_writer(io::stdout().lock(), &result)?;
    Ok(())
}
