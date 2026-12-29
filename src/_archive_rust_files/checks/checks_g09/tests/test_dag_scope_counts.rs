//! The prose counts in the DAG summary must agree with the DAG itself.
//!
//! `claim_hygiene_scope` in dag/derivation_dag.json and the summary lines of dag/README.md
//! state how many nodes, edges, modules and theorems the graph has.  The validator checks
//! those strings for forbidden terms only, so they went stale each time nodes were added.
//! This test recomputes the figures from the JSON and fails when a stated figure differs.
//!
//! In the patterns below `{}` stands for one run of digits; the rest is literal text.

use checks_g09::textscan::{backticked_ids, find_counts, parenthesised_between};
use codex_check_common::{dag, repo_path};
use serde_json::Value;
use std::collections::BTreeSet;

struct Facts {
    dag: Value,
    readme: String,
    conditional: Vec<String>,
}

fn load() -> Facts {
    let dag = dag().unwrap();
    let readme = std::fs::read_to_string(repo_path("dag/README.md")).unwrap();
    let mut conditional: Vec<String> = nodes(&dag)
        .iter()
        .filter(|n| n["status_detail"] == "DERIVED_CONDITIONALLY")
        .map(|n| n["id"].as_str().unwrap().to_string())
        .collect();
    conditional.sort();
    Facts { dag, readme, conditional }
}

fn nodes(dag: &Value) -> &Vec<Value> {
    dag["nodes"].as_array().unwrap()
}

impl Facts {
    fn fact(&self, key: &str) -> u64 {
        let nodes = nodes(&self.dag);
        let edges = self.dag["edges"].as_array().unwrap();
        let modules = self.dag["lean_inventory"].as_array().unwrap();
        let bucket = |name: &str| nodes.iter().filter(|n| n["bucket"] == name).count();
        let derived_with = |prefix: &str| {
            nodes
                .iter()
                .filter(|n| n["bucket"] == "DERIVED" && n["id"].as_str().unwrap().starts_with(prefix))
                .count()
        };
        (match key {
            "nodes" => nodes.len(),
            "derived" => bucket("DERIVED"),
            "owed" => bucket("OWED"),
            "imagined" => bucket("IMAGINED"),
            "open" => nodes.iter().filter(|n| n["status_detail"] == "OPEN_PROOF_OBLIGATION").count(),
            "der" => derived_with("DER-"),
            "tfq" => derived_with("TFQ-"),
            "edges" => edges.len(),
            "admission_edges" => edges.iter().filter(|e| e["kind"] == "supplies_terms").count(),
            "modules" => modules.len(),
            "theorems" => {
                return modules.iter().map(|m| m["theorems_checked"].as_u64().expect("theorems_checked")).sum()
            }
            other => panic!("unknown fact {other}"),
        }) as u64
    }

    fn expect(&self, text: &str, pattern: &str, keys: &[&str]) {
        let stated = find_counts(text, pattern).unwrap_or_else(|| panic!("pattern not found: {pattern}"));
        let actual: Vec<u64> = keys.iter().map(|k| self.fact(k)).collect();
        assert_eq!(stated, actual, "{keys:?}: text says {stated:?}, the DAG has {actual:?}");
    }

    fn scope(&self, field: &str) -> &str {
        self.dag["claim_hygiene_scope"][field].as_str().unwrap()
    }
}

#[test]
fn buckets_block() {
    let f = load();
    for (name, key) in [("DERIVED", "derived"), ("OWED", "owed"), ("IMAGINED", "imagined")] {
        assert_eq!(f.dag["buckets"][name]["count"].as_u64(), Some(f.fact(key)), "{name}");
    }
}

#[test]
fn claim_hygiene_scope() {
    let f = load();
    f.expect(
        f.scope("supports"),
        "separating {} derived results (checked by {} constructive Lean 4.33.0 theorems across {} modules",
        &["derived", "theorems", "modules"],
    );
    f.expect(
        f.scope("supports"),
        "{} supplied terms and historical or open obligations, and {} planned",
        &["owed", "imagined"],
    );
    f.expect(f.scope("does_not_support"), "the {} open proof obligations", &["open"]);
    f.expect(
        f.scope("narrowest_defensible_claim"),
        "{}-node derivation DAG is explicitly typed as DERIVED ({}), OWED ({}), \
         or IMAGINED ({}), all {} theorems across {} Lean modules",
        &["nodes", "derived", "owed", "imagined", "theorems", "modules"],
    );
}

#[test]
fn readme_summary() {
    let f = load();
    f.expect(&f.readme, "`DERIVED` ({} nodes: {} `DER-*` and {} `TFQ-*`)", &["derived", "der", "tfq"]);
    f.expect(&f.readme, "Lean 4.33.0 ({} theorems across {} modules with SHA-256", &["theorems", "modules"]);
    f.expect(
        &f.readme,
        ": {} nodes ({} `DERIVED`, {} `OWED`, {} `IMAGINED`), {} edges \
         ({} `supplies_terms`), and a `lean_inventory` of {} modules with \
         {} theorems",
        &["nodes", "derived", "owed", "imagined", "edges", "admission_edges", "modules", "theorems"],
    );
    f.expect(
        &f.readme,
        "all {} nodes and {} directed edges ({} `supplies_terms` edges)",
        &["nodes", "edges", "admission_edges"],
    );
    f.expect(&f.readme, "across all {} Lean modules (`{}` total theorems)", &["modules", "theorems"]);
}

#[test]
fn readme_conditional_list() {
    let f = load();
    let found = parenthesised_between(&f.readme, "model assumption (", ") carry `status_detail")
        .expect("the conditional-node sentence");
    let mut stated = backticked_ids(found);
    stated.sort();
    assert_eq!(stated, f.conditional);
}

/// The bridge list names both unresolved providers and providers with checked prices.
#[test]
fn readme_conditional_bridges() {
    let f = load();
    let found = parenthesised_between(&f.readme, "from their upstream `OWED` bridge nodes (", ")")
        .expect("the bridge-node sentence");
    let mut stated = backticked_ids(found);
    stated.sort();
    let open: BTreeSet<&str> = nodes(&f.dag)
        .iter()
        .filter(|n| matches!(n["status_detail"].as_str(), Some("OPEN_PROOF_OBLIGATION" | "PRICED_PROOF_OBLIGATION")))
        .map(|n| n["id"].as_str().unwrap())
        .collect();
    let actual: BTreeSet<&str> = f.dag["edges"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|e| {
            e["kind"] == "supplies_terms"
                && f.conditional.iter().any(|c| e["to"] == c.as_str())
                && e["from"].as_str().is_some_and(|from| open.contains(from))
        })
        .map(|e| e["from"].as_str().unwrap())
        .collect();
    // Python sorts by code point; so does `BTreeSet<&str>`.
    assert_eq!(stated, actual.into_iter().collect::<Vec<_>>());
}
