//! Machine check between the ANA-010 DAG, the main DAG and the correspondence receipt.
//!
//! It checks that the three records point at each other consistently. It does not
//! decide whether a theorem means what an obligation says.
//!
//! AuthorityEffect: None.

use serde_json::Value;
use sha2::{Digest, Sha256};
use std::collections::BTreeMap;
use std::path::PathBuf;

const ANA: &str = "atlas/ANA-010-NORMAL-FORMS";
const RECEIPT: &str = "dag/derivations/bqnf/receipts/correspondence_2026_12_30.json";
/// Local rows with no main DAG entry. Each is a registration still owed.
const UNMAPPED: [&str; 3] = [
    "bqnf.rust_exactness_checker",
    "bqnf.simulator_replay",
    "ext.bqnf.witnessed_difference",
];
const ALLOWED_AXIOMS: [&str; 2] = ["propext", "Quot.sound"];

fn repo() -> PathBuf {
    PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../..")
}

fn load(path: &str) -> Value {
    let text = std::fs::read_to_string(repo().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
    serde_json::from_str(&text).unwrap_or_else(|e| panic!("{path}: {e}"))
}

fn strings(v: &Value) -> Vec<String> {
    v.as_array()
        .map(|a| a.iter().filter_map(|x| x.as_str().map(str::to_owned)).collect())
        .unwrap_or_default()
}

fn text<'a>(v: &'a Value, key: &str) -> &'a str {
    v[key].as_str().unwrap_or_else(|| panic!("missing {key} in {v}"))
}

fn by_id(nodes: &Value) -> BTreeMap<String, Value> {
    let list = nodes.get("nodes").unwrap_or(nodes).as_array().expect("node list");
    list.iter().map(|n| (text(n, "id").to_owned(), n.clone())).collect()
}

fn local_nodes() -> BTreeMap<String, Value> {
    let dag = load(&format!("{ANA}/dag/derivation_dag.json"));
    let mut all = by_id(&dag);
    for part in strings(&dag["corpus_nodes"]) {
        all.extend(by_id(&load(&format!("{ANA}/{part}"))));
    }
    all
}

/// `needle` occurs in `hay` and is not a piece of a longer identifier.
fn mentions(hay: &str, needle: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    hay.match_indices(needle).any(|(i, _)| {
        !hay[..i].chars().next_back().is_some_and(|c| part(c) || c == '.' || c == '-')
            && !hay[i + needle.len()..].chars().next().is_some_and(part)
    })
}

#[test]
fn local_rows_resolve_to_matching_main_rows() {
    let main = by_id(&load("dag/derivation_dag.json"));
    for (id, node) in local_nodes() {
        if !["obl.", "bqnf.", "ext."].iter().any(|p| id.starts_with(p)) {
            continue;
        }
        let ids = strings(&node["main_dag_ids"]);
        assert_eq!(ids.is_empty(), UNMAPPED.contains(&id.as_str()), "{id}");
        for target in ids {
            let row = main.get(&target).unwrap_or_else(|| panic!("{id}: no {target}"));
            let key = if let Some(k) = id.strip_prefix("obl.") {
                Some(k.to_owned())
            } else {
                id.strip_prefix("bqnf.obligation.").map(|k| format!("bqnf.{k}"))
            };
            match key {
                Some(k) => assert!(mentions(text(row, "statement"), &k), "{id}: {target}"),
                None => {
                    let short = |t: &String| t.rsplit('.').next().unwrap_or(t).to_owned();
                    let theirs: Vec<String> =
                        strings(&row["artifacts"]["lean_theorems"]).iter().map(short).collect();
                    let ours = strings(&node["lean_theorems"]);
                    assert!(ours.iter().any(|t| theirs.contains(&short(t))), "{id}: {target}");
                }
            }
        }
    }
}

#[test]
fn receipt_agrees_with_both_dags_and_with_sources() {
    let receipt = load(&format!("{ANA}/{RECEIPT}"));
    let local = local_nodes();
    let main = by_id(&load("dag/derivation_dag.json"));
    let decls = receipt["declarations"].as_object().expect("declarations");
    for (name, d) in decls {
        let path = text(d, "source");
        let bytes = std::fs::read(repo().join(path)).unwrap_or_else(|e| panic!("{path}: {e}"));
        let digest: String = Sha256::digest(&bytes).iter().map(|b| format!("{b:02x}")).collect();
        assert_eq!(digest, text(d, "source_sha256"), "{name}: {path} changed since the receipt");
    }
    let mut seen = Vec::new();
    for record in receipt["records"].as_array().expect("records") {
        let id = text(record, "obligation");
        let node = &local[id];
        seen.push(id.to_owned());
        assert_eq!(record["disposition"], node["status"], "{id}");
        assert_eq!(record["theorems"], node.get("lean_theorems").cloned().unwrap_or_else(|| Value::Array(vec![])), "{id}");
        let now: Vec<&str> = strings(&record["main_dag_ids"]).iter().map(|m| text(&main[m], "bucket")).collect();
        assert_eq!(strings(&record["main_status"]), now, "{id}: main DAG status moved");
        if node["status"] == "PROVED_LEAN" {
            for t in strings(&record["theorems"]) {
                let d = decls.get(&t).unwrap_or_else(|| panic!("{id}: no declaration {t}"));
                for axiom in strings(&d["transitive_axioms"]) {
                    assert!(ALLOWED_AXIOMS.contains(&axiom.as_str()), "{id}: {t} uses {axiom}");
                }
            }
        }
    }
    for (id, node) in &local {
        if node["status"] == "PROVED_LEAN" {
            assert!(seen.contains(id), "{id}: PROVED_LEAN without a receipt record");
        }
    }
}
