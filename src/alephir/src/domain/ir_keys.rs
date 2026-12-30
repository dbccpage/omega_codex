//! Pure IR identity keys and domain summary/filter/report DTOs.
//!
//! AuthorityEffect: None.
//!
//! Extracted from `store.rs` so key computation and domain contracts carry
//! zero SQLite or filesystem dependencies.

use crate::domain::expr::{canonical_json, extract_dep_names, sha256_hex, Budget};
use crate::outcome::EngineError;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value};
use std::collections::BTreeSet;
use std::path::PathBuf;

pub const SCHEMA_VERSION: i32 = 4;
pub const CORPUS_CONTRACT_VERSION: &str = "export-ir-v1";

/// Version the scope encoding so existing import-closure values cannot be mistaken for it.
pub const BUILD_SCOPE_PREFIX: &str = "build/v1:";

fn sha_value(v: &Value) -> Result<String, EngineError> {
    Ok(sha256_hex(canonical_json(v)?.as_bytes()))
}

/// Match `aleph_ir.ir._name_str`.
pub fn name_str(comps: &Value) -> String {
    match comps {
        Value::Null => String::new(),
        Value::Array(arr) if arr.len() == 2 => {
            let p = name_str(&arr[0]);
            let leaf = match &arr[1] {
                Value::String(s) => s.clone(),
                other => other.to_string(),
            };
            if p.is_empty() {
                leaf
            } else {
                format!("{p}.{leaf}")
            }
        }
        Value::String(s) => s.clone(),
        other => other.to_string(),
    }
}

/// Match `aleph_ir.ir.skeleton`.
pub fn skeleton(tree: &Value) -> Value {
    let Some(arr) = tree.as_array() else {
        return json!(["invalid"]);
    };
    let Some(tag) = arr.first().and_then(Value::as_str) else {
        return json!(["invalid"]);
    };
    match tag {
        "c" if arr.len() >= 2 => json!(["c", name_str(&arr[1])]),
        "@" if arr.len() >= 3 => json!(["@", skeleton(&arr[1]), skeleton(&arr[2])]),
        "lam" | "pi" if arr.len() >= 4 => {
            json!([tag, arr[1], skeleton(&arr[2]), skeleton(&arr[3])])
        }
        "let" if arr.len() >= 5 => {
            json!([
                "let",
                skeleton(&arr[2]),
                skeleton(&arr[3]),
                skeleton(&arr[4])
            ])
        }
        "proj" if arr.len() >= 4 => json!(["proj", name_str(&arr[1]), arr[2], skeleton(&arr[3])]),
        "v" if arr.len() >= 2 => json!(["v", arr[1]]),
        "sort" => json!(["sort"]),
        "nat" | "str" => json!([tag]),
        other => json!([other]),
    }
}

/// Match `aleph_ir.ir.head_constant`.
pub fn head_constant(mut tree: &Value) -> Option<String> {
    loop {
        let arr = tree.as_array()?;
        match arr.first().and_then(Value::as_str)? {
            "@" if arr.len() >= 2 => tree = &arr[1],
            "c" if arr.len() >= 2 => return Some(name_str(&arr[1])),
            _ => return None,
        }
    }
}

/// Match `aleph_ir.ir.exact_key`.
pub fn exact_key(
    universe_count: i64,
    type_tree: &Value,
    body_tree: Option<&Value>,
) -> Result<String, EngineError> {
    let body = body_tree.cloned().unwrap_or(Value::Null);
    sha_value(&json!([universe_count, type_tree, body]))
}

/// Match `aleph_ir.ir.type_key`.
pub fn type_key(universe_count: i64, type_tree: &Value) -> Result<String, EngineError> {
    sha_value(&json!([universe_count, type_tree]))
}

/// Match `aleph_ir.ir.skeleton_key`.
pub fn skeleton_key(universe_count: i64, type_tree: &Value) -> Result<String, EngineError> {
    sha_value(&json!([universe_count, skeleton(type_tree)]))
}

pub fn is_sha256(s: &str) -> bool {
    s.len() == 64
        && s.bytes()
            .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))
}

pub fn build_scope_parts(scope: &str) -> (Option<String>, Option<String>) {
    scope
        .strip_prefix(BUILD_SCOPE_PREFIX)
        .and_then(|rest| rest.split_once(':'))
        .map(|(env, artifact)| (Some(env.to_owned()), Some(artifact.to_owned())))
        .unwrap_or_default()
}

pub type DependencyPairs = BTreeSet<(String, String)>;

pub fn record_dep_pairs(row: &Value) -> Option<DependencyPairs> {
    let mut set = DependencyPairs::new();
    for (field, slot) in [("deps_type", "type"), ("deps_body", "body")] {
        let value = row.get(field)?;
        let names = value.as_array()?;
        if names.iter().any(|v| v.as_str().is_none_or(str::is_empty)) {
            return None;
        }
        for dep in extract_dep_names(Some(value)) {
            set.insert((slot.to_owned(), dep));
        }
    }
    Some(set)
}

#[derive(Clone, Debug)]
pub struct IngestConfig {
    pub db_path: PathBuf,
    pub compiler_identity: String,
    pub exporter_identity: String,
    pub proof_body_policy: String,
    pub package: String,
    pub source_sha256: String,
    pub owner: String,
    pub batch_size: usize,
    pub resume: bool,
    pub budget: Budget,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct IngestReport {
    pub db_path: String,
    pub schema_version: i32,
    pub representation_version: String,
    pub corpus_contract_version: String,
    pub snapshot_digest: String,
    pub compiler_identity: String,
    pub exporter_identity: String,
    pub declarations_seen: usize,
    pub declarations_inserted: usize,
    pub declarations_duplicate: usize,
    pub transactions_committed: usize,
    pub unique_dag_nodes_in_run: usize,
    pub total_expr_visits_in_run: usize,
    pub deps_inserted: usize,
    pub sigs_inserted: usize,
    pub elapsed_us: u128,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct FamilyCluster {
    pub key: String,
    pub count: usize,
    pub distinct_modules: usize,
    pub sample_names: Vec<String>,
    #[serde(default)]
    pub sample_decl_ids: Vec<i64>,
    pub classification: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepHub {
    pub target_name: String,
    pub incoming_edges: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct FamilyAnalysisReport {
    pub db_path: String,
    pub total_active_decls: usize,
    pub indexed_sig_decls: usize,
    pub missing_sig_decls: usize,
    pub index_coverage_complete: bool,
    pub thm_def_count: usize,
    pub old_head_constant_non_null: usize,
    pub conclusion_head_non_null: usize,
    pub with_body_count: usize,
    pub thm_with_body_count: usize,
    pub total_dep_edges: usize,
    pub max_coercion_depth: usize,
    pub basis_hint_counts: std::collections::BTreeMap<String, usize>,
    pub coercion_depth_histogram: std::collections::BTreeMap<String, usize>,
    #[serde(default)]
    pub exact_expression_clusters: Vec<FamilyCluster>,
    #[serde(default)]
    pub shared_body_clusters: Vec<FamilyCluster>,
    pub exact_type_clusters: Vec<FamilyCluster>,
    pub stripped_type_clusters: Vec<FamilyCluster>,
    pub coercion_stripped_clusters: Vec<FamilyCluster>,
    pub top_dep_hubs: Vec<DepHub>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepNodeInfo {
    pub node_id: String,
    pub name: String,
    pub status: String,
    pub decl_id: Option<i64>,
    pub module: Option<String>,
    pub package: Option<String>,
    pub checked_toolchain: Option<String>,
    pub environment_sha256: Option<String>,
    pub artifact_sha256: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepEdge {
    pub from_name: String,
    pub to_name: String,
    pub slot: String,
    pub binding: String,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DepQueryReport {
    pub db_path: String,
    pub root: String,
    pub direction: String,
    pub max_depth: usize,
    pub indexed_sig_decls: usize,
    pub total_active_decls: usize,
    pub index_coverage_complete: bool,
    pub boundary_edges_omitted: usize,
    pub ambiguous_reverse_lookups: usize,
    pub nodes: Vec<String>,
    pub node_details: Vec<DepNodeInfo>,
    pub node_statuses: std::collections::BTreeMap<String, String>,
    pub status_counts: std::collections::BTreeMap<String, usize>,
    pub edges: Vec<DepEdge>,
    pub truncated: bool,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct BackfillReport {
    pub db_path: String,
    pub schema_version: i32,
    pub declarations_scanned: usize,
    pub sigs_inserted: usize,
    pub deps_inserted: usize,
    pub total_active_decls: usize,
    pub indexed_sig_decls: usize,
    pub missing_sig_decls: usize,
    pub index_coverage_complete: bool,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct QueryFilter {
    pub name: Option<String>,
    pub module: Option<String>,
    pub contains: Option<String>,
    pub exact_key: Option<String>,
    pub type_key: Option<String>,
    pub kind: Option<String>,
    pub limit: usize,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DeclarationSummary {
    pub id: i64,
    pub module: String,
    pub name: String,
    pub kind: String,
    pub owner: String,
    pub universe_count: i64,
    pub exact_key: String,
    pub type_key: String,
    pub skeleton_key: String,
    pub head_constant: Option<String>,
    pub checked_toolchain: String,
    pub package: String,
    pub source_sha256: String,
    #[serde(default)]
    pub module_build_id: Option<i64>,
    #[serde(default)]
    pub environment_sha256: Option<String>,
    #[serde(default)]
    pub artifact_sha256: Option<String>,
}

#[derive(Clone, PartialEq, Eq, Debug, Serialize, Deserialize)]
pub struct DeclarationDetail {
    pub summary: DeclarationSummary,
    pub level_params: Vec<String>,
    pub type_tree: Value,
    pub body_tree: Option<Value>,
    pub record_json: String,
    pub verified_round_trip: bool,
}
