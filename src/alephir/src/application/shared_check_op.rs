//! `aleph-ir shared-correspondence`: check that a `--shared-exprs` export and a
//! tree export of the same modules carry the same records (phase 10.1B).
//!
//! For every record name in either file: each tree member (`type_tree`,
//! `body_tree`) and each binder list (`type_binders`, `body_binders`) of the
//! tree export must equal, as SHA-256 of its compact JSON text, the expansion
//! of the shared table; every other member must be equal as JSON. The tree
//! file is read one line at a time and a member is parsed only when it is
//! small (`--parse-limit`, default 32 MiB): a larger member is hashed from its
//! raw bytes, and the report counts how many members were checked both ways
//! (raw bytes equal to the canonical text) so the raw comparison is backed by
//! evidence on this export, not assumed.
//!
//! AuthorityEffect: None.

use crate::domain::accounting::sha256_hex;
use crate::domain::shared_expr::{top_level_spans, SharedView};
use crate::outcome::{EngineError, EngineResult, MathematicalOutcome, RefusalReason};
use serde::Serialize;
use serde_json::{Map, Value};
use std::collections::BTreeMap;
use std::io::{BufRead, BufReader};
use std::path::Path;

pub const SCHEMA: &str = "aleph_ir.shared-correspondence/v1";
const TREE_KEYS: [&str; 4] = ["type_tree", "body_tree", "type_binders", "body_binders"];
const SHARED_ONLY: [&str; 4] = ["expr_encoding", "expr_nodes", "type_root", "body_root"];

#[derive(Debug, Default, Serialize)]
pub struct CorrespondenceReport {
    pub schema: String,
    pub authority_effect: String,
    pub relation: String,
    pub shared_file: String,
    pub tree_file: String,
    pub shared_file_bytes: u64,
    pub tree_file_bytes: u64,
    pub records_shared: usize,
    pub records_tree: usize,
    pub records_equal: usize,
    pub mismatches: Vec<String>,
    pub mismatch_count: usize,
    pub only_in_shared: Vec<String>,
    pub only_in_tree: Vec<String>,
    pub largest_tree_line_bytes: u64,
    pub largest_shared_line_bytes: u64,
    pub largest_tree_line_name: String,
    pub expanded_tree_bytes_total: u64,
    pub members_checked_raw_and_canonical: usize,
    pub members_raw_equal_canonical: usize,
    pub members_checked_raw_only: usize,
}

/// What one shared record must reproduce: digests of the tree members and
/// canonical JSON of every other member.
struct Expected {
    trees: BTreeMap<&'static str, (String, u64)>,
    others: BTreeMap<String, String>,
}

fn canon(v: &Value) -> String {
    serde_json::to_string(v).unwrap_or_default()
}

/// `structured_names` minus the binder lists (a shared record keeps binder
/// names inside its table; the tree-order lists are compared as binders).
fn strip_structured(v: &Value) -> Value {
    let mut v = v.clone();
    if let Some(o) = v.as_object_mut() {
        o.remove("type_binders");
        o.remove("body_binders");
    }
    v
}

fn expected_of(rec: &Map<String, Value>) -> Result<Expected, String> {
    let view = SharedView::of(rec).map_err(|e| e.refusal().detail)?;
    let mut trees = BTreeMap::new();
    trees.insert("type_tree", view.tree_sha256(view.type_root).map_err(|e| e.refusal().detail)?);
    let null = (sha256_hex(b"null"), 4u64);
    trees.insert(
        "body_tree",
        match view.body_root {
            Some(b) => view.tree_sha256(b).map_err(|e| e.refusal().detail)?,
            None => null,
        },
    );
    let lim = u64::MAX;
    let tb = canon(&Value::Array(view.binders_preorder(view.type_root, lim).map_err(|e| e.refusal().detail)?));
    trees.insert("type_binders", (sha256_hex(tb.as_bytes()), tb.len() as u64));
    let bb = match view.body_root {
        Some(b) => canon(&Value::Array(view.binders_preorder(b, lim).map_err(|e| e.refusal().detail)?)),
        None => "[]".into(),
    };
    trees.insert("body_binders", (sha256_hex(bb.as_bytes()), bb.len() as u64));
    let mut others = BTreeMap::new();
    for (k, v) in rec {
        if SHARED_ONLY.contains(&k.as_str()) || TREE_KEYS.contains(&k.as_str()) {
            continue;
        }
        let v = if k == "structured_names" { strip_structured(v) } else { v.clone() };
        others.insert(k.clone(), canon(&v));
    }
    Ok(Expected { trees, others })
}

fn io(path: &Path, e: std::io::Error) -> EngineError {
    EngineError::new("io-error", format!("{}: {e}", path.display()))
}

pub fn run_correspondence(shared: &Path, tree: &Path, parse_limit: usize) -> EngineResult<CorrespondenceReport> {
    let mut rep = CorrespondenceReport {
        schema: SCHEMA.into(),
        authority_effect: crate::outcome::AUTHORITY_EFFECT.into(),
        relation: "for each record: expand(shared table, root) == tree member as compact JSON (SHA-256 of the text), binder lists equal in tree pre-order, every other member equal as JSON; structured_names compared without its binder lists".into(),
        shared_file: shared.display().to_string(),
        tree_file: tree.display().to_string(),
        shared_file_bytes: std::fs::metadata(shared).map_err(|e| io(shared, e))?.len(),
        tree_file_bytes: std::fs::metadata(tree).map_err(|e| io(tree, e))?.len(),
        ..CorrespondenceReport::default()
    };
    let mut want: BTreeMap<String, Expected> = BTreeMap::new();
    let mut buf: Vec<u8> = Vec::new();
    let mut r = BufReader::new(std::fs::File::open(shared).map_err(|e| io(shared, e))?);
    loop {
        buf.clear();
        let n = r.read_until(b'\n', &mut buf).map_err(|e| io(shared, e))?;
        if n == 0 {
            break;
        }
        if buf.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        rep.largest_shared_line_bytes = rep.largest_shared_line_bytes.max(n as u64);
        crate::infrastructure::memory_cap::admit_bytes("shared-correspondence", n as u64, 40)?;
        let v = crate::infrastructure::jsonl::parse_json_bounded(&String::from_utf8_lossy(&buf), crate::infrastructure::jsonl::MAX_JSON_DEPTH)?;
        let Some(obj) = v.as_object() else {
            return Ok(MathematicalOutcome::Refused(RefusalReason::new("malformed-record", "shared line is not an object")));
        };
        let name = obj.get("name").and_then(Value::as_str).unwrap_or("").to_owned();
        match expected_of(obj) {
            Ok(e) => {
                rep.expanded_tree_bytes_total += e.trees["body_tree"].1 + e.trees["type_tree"].1;
                if want.insert(name.clone(), e).is_some() {
                    rep.mismatches.push(format!("{name}: twice in the shared export"));
                }
            }
            Err(d) => rep.mismatches.push(format!("{name}: shared record refused: {d}")),
        }
        rep.records_shared += 1;
    }
    let mut r = BufReader::new(std::fs::File::open(tree).map_err(|e| io(tree, e))?);
    let mut seen = std::collections::BTreeSet::new();
    loop {
        buf.clear();
        let n = r.read_until(b'\n', &mut buf).map_err(|e| io(tree, e))?;
        if n == 0 {
            break;
        }
        if buf.iter().all(u8::is_ascii_whitespace) {
            continue;
        }
        rep.records_tree += 1;
        while buf.last().is_some_and(u8::is_ascii_whitespace) {
            buf.pop();
        }
        let spans = top_level_spans(&buf).map_err(|e| EngineError::new("malformed-record", e))?;
        let name = spans
            .iter()
            .find(|(k, _, _)| k == "name")
            .and_then(|(_, a, b)| serde_json::from_slice::<Value>(&buf[*a..*b]).ok())
            .and_then(|v| v.as_str().map(str::to_owned))
            .unwrap_or_default();
        if n as u64 > rep.largest_tree_line_bytes {
            rep.largest_tree_line_bytes = n as u64;
            rep.largest_tree_line_name = name.clone();
        }
        seen.insert(name.clone());
        let Some(exp) = want.get(&name) else {
            rep.only_in_tree.push(name);
            continue;
        };
        let mut bad: Vec<String> = Vec::new();
        let mut keys_seen = std::collections::BTreeSet::new();
        for (k, a, b) in &spans {
            let raw = &buf[*a..*b];
            keys_seen.insert(k.clone());
            if let Some((sha, _)) = exp.trees.get(k.as_str()) {
                let raw_sha = sha256_hex(raw);
                let got = if raw.len() <= parse_limit {
                    let v = crate::infrastructure::jsonl::parse_json_bounded(&String::from_utf8_lossy(raw), crate::infrastructure::jsonl::MAX_JSON_DEPTH)?;
                    let c = sha256_hex(canon(&v).as_bytes());
                    rep.members_checked_raw_and_canonical += 1;
                    if c == raw_sha {
                        rep.members_raw_equal_canonical += 1;
                    }
                    c
                } else {
                    rep.members_checked_raw_only += 1;
                    raw_sha
                };
                if &got != sha {
                    bad.push(k.clone());
                }
            } else {
                let v: Value = crate::infrastructure::jsonl::parse_json_bounded(&String::from_utf8_lossy(raw), crate::infrastructure::jsonl::MAX_JSON_DEPTH)?;
                let v = if k == "structured_names" { strip_structured(&v) } else { v };
                if exp.others.get(k) != Some(&canon(&v)) {
                    bad.push(k.clone());
                }
            }
        }
        for k in exp.others.keys() {
            if !keys_seen.contains(k) {
                bad.push(format!("{k} (missing in tree export)"));
            }
        }
        if bad.is_empty() {
            rep.records_equal += 1;
        } else {
            rep.mismatches.push(format!("{name}: {}", bad.join(", ")));
        }
    }
    rep.only_in_shared = want.keys().filter(|k| !seen.contains(*k)).cloned().collect();
    rep.mismatch_count = rep.mismatches.len();
    rep.mismatches.truncate(50);
    Ok(MathematicalOutcome::Accepted(rep))
}
