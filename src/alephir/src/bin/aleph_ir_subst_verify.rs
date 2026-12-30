//! Independent decoder/verifier for the experimental
//! `aleph_ir.subst-exp/v1` archive format.
//!
//! AuthorityEffect: None. Written from
//! `omega_engine/alephir/experiments/substitution_compression/FORMAT.md`
//! only; it shares no code with the Python encoder/decoder in that
//! folder, which is what makes its verdict independent evidence.
//! It decodes the archive and compares the records, in order and
//! field by field, against a reference JSONL of production canonical
//! records. Canonical-record equality is not source-byte equality
//! and is not Lean kernel replay.
//!
//! Usage: aleph-ir-subst-verify --archive A.json --reference R.jsonl
//! Prints one JSON report object on stdout; exit 0 iff `ok`.

use aleph_ir::infrastructure::jsonl::{parse_json_bounded, MAX_JSON_DEPTH};
use aleph_ir::outcome::EngineError;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::env;
use std::fs;
use std::process::ExitCode;

const FIELDS: [&str; 13] = [
    "schema_version",
    "module",
    "source_file",
    "name",
    "kind",
    "level_params",
    "type_tree",
    "body_tree",
    "type_binders",
    "body_binders",
    "deps_type",
    "deps_body",
    "extra",
];

const NODE_BUDGET: u64 = 100_000_000;

fn child_positions(tag: &str) -> &'static [usize] {
    match tag {
        "@" => &[1, 2],
        "lam" | "pi" => &[2, 3],
        "let" => &[2, 3, 4],
        "proj" => &[3],
        _ => &[],
    }
}

fn is_hole(node: &Value) -> Option<&str> {
    let arr = node.as_array()?;
    if arr.len() == 2 && arr[0].as_str() == Some("hole") {
        arr[1].as_str()
    } else {
        None
    }
}

/// Hole names in first-occurrence traversal order (child positions
/// only), per FORMAT.md.
fn hole_order(template: &Value, order: &mut Vec<String>) {
    let arr = match template.as_array() {
        Some(a) if !a.is_empty() => a,
        _ => return,
    };
    if let Some(name) = is_hole(template) {
        if !order.iter().any(|n| n == name) {
            order.push(name.to_string());
        }
        return;
    }
    let tag = arr[0].as_str().unwrap_or("");
    for &index in child_positions(tag) {
        if let Some(child) = arr.get(index) {
            hole_order(child, order);
        }
    }
}

/// Substitute at child positions (and the root); metadata positions
/// are copied verbatim even when hole-shaped.
fn substitute(node: &Value, theta: &BTreeMap<String, Value>) -> Result<Value, EngineError> {
    if let Some(name) = is_hole(node) {
        return theta
            .get(name)
            .cloned()
            .ok_or_else(|| EngineError::new("unknown-hole", format!("unknown hole {name}")));
    }
    let arr = match node.as_array() {
        Some(a) if !a.is_empty() => a,
        _ => return Ok(node.clone()),
    };
    let tag = arr[0].as_str().unwrap_or("");
    let positions = child_positions(tag);
    let mut out = Vec::with_capacity(arr.len());
    for (index, part) in arr.iter().enumerate() {
        if positions.contains(&index) {
            out.push(substitute(part, theta)?);
        } else {
            out.push(part.clone());
        }
    }
    Ok(Value::Array(out))
}

fn node_count(node: &Value) -> u64 {
    match node.as_array() {
        None => 1,
        Some(arr) => 1 + arr.iter().map(node_count).sum::<u64>(),
    }
}

fn decode_tree(
    encoded: &Value,
    rules: &[Value],
    budget: &mut u64,
) -> Result<Value, EngineError> {
    let obj = encoded
        .as_object()
        .ok_or_else(|| EngineError::new("tree encoding shape", ""))?;
    if obj.len() == 1 {
        if let Some(tree) = obj.get("l") {
            let cost = node_count(tree);
            if cost > *budget {
                return Err(EngineError::new("expansion-budget", ""));
            }
            *budget -= cost;
            return Ok(tree.clone());
        }
    }
    if obj.len() != 2 {
        return Err(EngineError::new("tree encoding shape", ""));
    }
    let Some(r_val) = obj.get("r") else {
        return Err(EngineError::new("tree encoding shape", ""));
    };
    let Some(res_val) = obj.get("res") else {
        return Err(EngineError::new("tree encoding shape", ""));
    };
    let index = r_val
        .as_u64()
        .ok_or_else(|| EngineError::new("missing-rule", ""))? as usize;
    let template = rules
        .get(index)
        .ok_or_else(|| EngineError::new("missing-rule", ""))?;
    let residuals = res_val
        .as_array()
        .ok_or_else(|| EngineError::new("residual-count", ""))?;
    let mut order = Vec::new();
    hole_order(template, &mut order);
    if residuals.len() != order.len() {
        return Err(EngineError::new("residual-count", ""));
    }
    let theta: BTreeMap<String, Value> = order
        .into_iter()
        .zip(residuals.iter().cloned())
        .collect();
    let tree = substitute(template, &theta)?;
    let cost = node_count(&tree);
    if cost > *budget {
        return Err(EngineError::new("expansion-budget", ""));
    }
    *budget -= cost;
    Ok(tree)
}

fn decode_records(archive: &Value) -> Result<Vec<Value>, EngineError> {
    let obj = archive
        .as_object()
        .ok_or_else(|| EngineError::new("archive shape", ""))?;
    if obj.get("encoding").and_then(Value::as_str) != Some("subst") {
        return Err(EngineError::new("unknown encoding", ""));
    }
    if obj.get("schema").and_then(Value::as_str) != Some("aleph_ir.subst-exp/v1") {
        return Err(EngineError::new("schema", ""));
    }
    let rules = obj
        .get("rules")
        .and_then(Value::as_array)
        .ok_or_else(|| EngineError::new("archive shape", ""))?;
    let declarations = obj
        .get("declarations")
        .and_then(Value::as_array)
        .ok_or_else(|| EngineError::new("archive shape", ""))?;
    let declared = obj
        .get("declaration_count")
        .and_then(Value::as_u64)
        .ok_or_else(|| EngineError::new("count-mismatch", ""))?;
    if declared as usize != declarations.len() {
        return Err(EngineError::new("count-mismatch", ""));
    }
    let mut budget = NODE_BUDGET;
    let mut rows = Vec::with_capacity(declarations.len());
    for decl in declarations {
        let decl = decl
            .as_object()
            .ok_or_else(|| EngineError::new("archive shape", ""))?;
        let mut row = Map::new();
        for (key, value) in decl {
            if key != "type" && key != "body" {
                row.insert(key.clone(), value.clone());
            }
        }
        let type_enc = decl
            .get("type")
            .ok_or_else(|| EngineError::new("archive shape", ""))?;
        row.insert(
            "type_tree".to_string(),
            decode_tree(type_enc, rules, &mut budget)?,
        );
        match decl.get("body") {
            Some(Value::Null) => {
                row.insert("body_tree".to_string(), Value::Null);
            }
            Some(body_enc) => {
                row.insert(
                    "body_tree".to_string(),
                    decode_tree(body_enc, rules, &mut budget)?,
                );
            }
            None => return Err(EngineError::new("archive shape", "")),
        }
        rows.push(Value::Object(row));
    }
    Ok(rows)
}

fn field_of<'a>(row: &'a Value, field: &str) -> Option<&'a Value> {
    row.as_object().and_then(|obj| obj.get(field))
}

fn run() -> (Value, bool) {
    let args: Vec<String> = env::args().collect();
    let mut archive_path = String::new();
    let mut reference_path = String::new();
    let mut i = 1;
    while i < args.len() {
        match args[i].as_str() {
            "--archive" => {
                archive_path = args.get(i + 1).cloned().unwrap_or_default();
                i += 2;
            }
            "--reference" => {
                reference_path = args.get(i + 1).cloned().unwrap_or_default();
                i += 2;
            }
            _ => {
                i += 1;
            }
        }
    }
    let fail = |reason: &str| {
        (
            serde_json::json!({
                "ok": false,
                "independent_implementation": true,
                "independent_process": true,
                "kernel_replay": false,
                "reasons": [reason],
            }),
            false,
        )
    };
    let archive_text = match fs::read_to_string(&archive_path) {
        Ok(text) => text,
        Err(_) => return fail("archive-unreadable"),
    };
    let archive: Value = match parse_json_bounded(&archive_text, MAX_JSON_DEPTH) {
        Ok(value) => value,
        Err(_) => return fail("corrupt-archive"),
    };
    let reference_text = match fs::read_to_string(&reference_path) {
        Ok(text) => text,
        Err(_) => return fail("reference-unreadable"),
    };
    let mut reference = Vec::new();
    for line in reference_text.lines() {
        if line.trim().is_empty() {
            continue;
        }
        match parse_json_bounded(line, MAX_JSON_DEPTH) {
            Ok(value) => reference.push(value),
            Err(_) => return fail("reference-corrupt"),
        }
    }
    let decoded = match decode_records(&archive) {
        Ok(rows) => rows,
        Err(err) => return fail(&err.code),
    };
    let mut mismatches = Vec::new();
    let mut field_mismatches: BTreeMap<String, u64> = BTreeMap::new();
    if reference.len() == decoded.len() {
        for (index, (src, dst)) in reference.iter().zip(decoded.iter()).enumerate() {
            let mut fields = Vec::new();
            for field in FIELDS {
                if field_of(src, field) != field_of(dst, field) {
                    fields.push(field.to_string());
                    *field_mismatches.entry(field.to_string()).or_insert(0) += 1;
                }
            }
            if !fields.is_empty() {
                mismatches.push(serde_json::json!({
                    "index": index,
                    "name": field_of(src, "name").cloned().unwrap_or(Value::Null),
                    "fields": fields,
                }));
            }
        }
    }
    let count_ok = reference.len() == decoded.len();
    let ok = count_ok && mismatches.is_empty();
    let mut reasons = Vec::new();
    if !count_ok {
        reasons.push("count-mismatch");
    }
    if !mismatches.is_empty() {
        reasons.push("record-mismatch");
    }
    (
        serde_json::json!({
            "ok": ok,
            "independent_implementation": true,
            "independent_process": true,
            "kernel_replay": false,
            "count_reference": reference.len(),
            "count_decoded": decoded.len(),
            "mismatches": mismatches,
            "field_mismatches": field_mismatches,
            "reasons": reasons,
        }),
        ok,
    )
}

fn main() -> ExitCode {
    let (report, ok) = run();
    println!(
        "{}",
        serde_json::to_string(&report).unwrap_or_else(|_| "{}".to_string())
    );
    if ok {
        ExitCode::SUCCESS
    } else {
        ExitCode::FAILURE
    }
}
