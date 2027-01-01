//! --- yaml
//! title: motif_mining
//! file_name: motif_mining.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/omega_engine/oe_infrastructure/motif_mining.rs
//! layer: Engine
//! layer_question: "Which lambdas, adaptively?"
//! note: >
//!   Adaptively selects and analyzes reasoning graph topologies based on failure
//!   modes. Contains a search loop over the trace corpus that selects which graph
//!   nodes to attribute failures to. That selection logic is an Engine.
//!   PyO3 surface (mine_motifs_rs, localize_failures_rs) connects to the Runtime.
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier
//! substrate: Rust
//! content_hash: c8fe976fdbceec2fc71c2dfdc44d8224607225baf8142756fab781f8f7727423
//! version: 1
//! ---
//! # Motif Mining — Epistemic obstruction analysis + operator synthesis
//!
//! Port of `anomalon_kernel/omega_py/engines/motif_mining.py` to Rust.
//!
//! This module provides Rust-accelerated motif mining for analyzing failure patterns
//! in epistemic traces. The core functions:
//!
//! - `mine_motifs_rs`: Scans unified_oe_trace.jsonl, counts failure modes, extracts graph motifs
//! - `localize_failures_rs`: Maps failure modes to specific reasoning graph nodes
//!
//! ## Design Decisions
//!
//! - Uses JSON-at-boundary pattern: Rust types are pure serde, PyO3 functions accept/return JSON strings
//! - Handles malformed JSON lines gracefully (skip and continue)
//! - Matches Python output format exactly for drop-in replacement
//!
//! ## Performance
//!
//! The Rust implementation is significantly faster than Python for large trace files
//! due to:
//! - Efficient serde_json parsing
//! - Single-pass HashMap counting
//! - No GIL contention

use pyo3::exceptions::{PyRuntimeError, PyValueError};
use pyo3::prelude::*;
use serde::{Deserialize, Serialize};
use std::collections::HashMap;
use std::fs::File;
use std::io::{BufRead, BufReader};
use std::path::Path;

// ---------------------------------------------------------------------------
// Domain Types (Pure Rust, serde only — no PyO3 macros)
// ---------------------------------------------------------------------------

/// Graph motif data for a topology signature.
///
/// Aggregates statistics about reasoning graphs that share the same
/// topological fingerprint (node count, edge count, branch/merge/dead-end counts).
#[derive(Clone, Debug, Serialize, Deserialize, Default)]
pub struct GraphMotifData {
    /// Number of occurrences of this topology signature
    pub count: usize,
    /// List of all failure modes observed with this topology
    pub failure_modes: Vec<String>,
    /// Sum of SBE purity values across all occurrences
    pub total_purity: f64,
    /// The topology type (e.g., "linear", "branching_dag")
    pub topology: String,
    /// Example node labels from the first occurrence
    pub example_node_labels: HashMap<String, String>,
}

/// Result of mining motifs from a trace file.
#[derive(Clone, Debug, Serialize, Deserialize, Default)]
pub struct MotifMiningResult {
    /// Failure mode -> count mapping
    pub motif_counts: HashMap<String, usize>,
    /// Topology signature -> graph motif data
    pub graph_motifs: HashMap<String, GraphMotifData>,
    /// Total number of traces scanned
    pub trace_count: usize,
    /// Number of traces with at least one failure mode
    pub fail_count: usize,
}

/// Failure localization keyword categories.
///
/// Maps conceptual categories to keywords that indicate node relevance.
const FAILURE_KEYWORDS: &[(&str, &[&str])] = &[
    ("cluster", &["cluster", "connected component", "partition"]),
    ("action", &["action", "hamiltonian", "weight", "boltzmann"]),
    ("bond", &["bond", "edge variable", "auxiliary"]),
    ("sign", &["sign", "parity", "permutation", "fermion"]),
    (
        "invariance",
        &["invariant", "invariance", "preserved", "unchanged"],
    ),
    (
        "cancellation",
        &["cancel", "pairing", "involution", "meron"],
    ),
    ("lattice", &["lattice", "site", "topology", "geometry"]),
    ("definition", &["defin", "struct", "type", "construct"]),
];

// ---------------------------------------------------------------------------
// Core Mining Logic (Pure Rust)
// ---------------------------------------------------------------------------

/// Mine structural motifs from an enriched trace JSONL file.
///
/// Reads the trace file line by line, extracting:
/// - Failure mode counts from verdict.failure_modes or top-level failure_modes
/// - Graph motif statistics from reasoning_graph fields
///
/// # Arguments
/// * `trace_path` - Path to the unified_oe_trace.jsonl file
///
/// # Returns
/// * `MotifMiningResult` containing all extracted statistics
pub fn mine_motifs_internal(trace_path: &Path) -> MotifMiningResult {
    let mut result = MotifMiningResult::default();

    // Handle missing file gracefully
    let file = match File::open(trace_path) {
        Ok(f) => f,
        Err(_) => return result,
    };

    let reader = BufReader::new(file);

    for line in reader.lines() {
        let line = match line {
            Ok(l) => l,
            Err(_) => continue,
        };

        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }

        result.trace_count += 1;

        // Parse JSON line, skip malformed
        let entry: serde_json::Value = match serde_json::from_str(trimmed) {
            Ok(v) => v,
            Err(_) => continue,
        };

        // Extract failure modes: try verdict.failure_modes first, then top-level
        let failure_modes = extract_failure_modes(&entry);

        if !failure_modes.is_empty() {
            result.fail_count += 1;
        }

        // Count failure modes
        for fm in &failure_modes {
            *result.motif_counts.entry(fm.clone()).or_insert(0) += 1;
        }

        // Extract graph motif if reasoning_graph exists and there are failures
        if !failure_modes.is_empty() {
            if let Some(rg) = entry.get("reasoning_graph") {
                let sig = build_topology_signature(rg);
                let topo = rg
                    .get("topology")
                    .and_then(|v| v.as_str())
                    .unwrap_or("unknown")
                    .to_string();
                let sbe_purity = entry
                    .get("sbe")
                    .and_then(|s| s.get("purity"))
                    .and_then(|p| p.as_f64())
                    .unwrap_or(0.0);

                let motif = result
                    .graph_motifs
                    .entry(sig)
                    .or_insert_with(|| GraphMotifData {
                        count: 0,
                        failure_modes: Vec::new(),
                        total_purity: 0.0,
                        topology: topo,
                        example_node_labels: extract_node_labels(rg),
                    });

                motif.count += 1;
                motif.failure_modes.extend(failure_modes.clone());
                motif.total_purity += sbe_purity;
            }
        }
    }

    result
}

/// Extract failure modes from a trace entry.
///
/// Tries verdict.failure_modes first, falls back to top-level failure_modes.
fn extract_failure_modes(entry: &serde_json::Value) -> Vec<String> {
    // Try verdict.failure_modes
    if let Some(verdict) = entry.get("verdict") {
        if let Some(fms) = verdict.get("failure_modes") {
            if let Some(arr) = fms.as_array() {
                let modes: Vec<String> = arr
                    .iter()
                    .filter_map(|v| v.as_str().map(String::from))
                    .collect();
                if !modes.is_empty() {
                    return modes;
                }
            }
        }
    }

    // Fall back to top-level failure_modes
    if let Some(fms) = entry.get("failure_modes") {
        if let Some(arr) = fms.as_array() {
            return arr
                .iter()
                .filter_map(|v| v.as_str().map(String::from))
                .collect();
        }
    }

    Vec::new()
}

/// Build a topology signature string from a reasoning graph.
///
/// Format: `{topology}:n{num_nodes}:e{num_edges}:b{branches}:m{merges}:d{dead_ends}`
fn build_topology_signature(rg: &serde_json::Value) -> String {
    let topo = rg
        .get("topology")
        .and_then(|v| v.as_str())
        .unwrap_or("unknown");
    let n_nodes = rg.get("num_nodes").and_then(|v| v.as_u64()).unwrap_or(0);
    let n_edges = rg
        .get("edges")
        .and_then(|v| v.as_array())
        .map(|a| a.len())
        .unwrap_or(0);
    let n_branches = rg
        .get("branch_points")
        .and_then(|v| v.as_array())
        .map(|a| a.len())
        .unwrap_or(0);
    let n_merges = rg
        .get("merge_points")
        .and_then(|v| v.as_array())
        .map(|a| a.len())
        .unwrap_or(0);
    let n_dead = rg
        .get("dead_ends")
        .and_then(|v| v.as_array())
        .map(|a| a.len())
        .unwrap_or(0);

    format!(
        "{}:n{}:e{}:b{}:m{}:d{}",
        topo, n_nodes, n_edges, n_branches, n_merges, n_dead
    )
}

/// Extract node labels from a reasoning graph.
///
/// Converts numeric keys to strings for JSON compatibility.
fn extract_node_labels(rg: &serde_json::Value) -> HashMap<String, String> {
    let mut labels = HashMap::new();

    if let Some(node_labels) = rg.get("node_labels") {
        if let Some(obj) = node_labels.as_object() {
            for (k, v) in obj {
                if let Some(s) = v.as_str() {
                    labels.insert(k.clone(), s.to_string());
                }
            }
        }
    }

    labels
}

/// Localize failures to specific nodes in a reasoning graph.
///
/// Uses keyword matching to identify which nodes are likely responsible
/// for each failure mode. Falls back to leaf nodes if no keyword matches.
///
/// # Arguments
/// * `merged_graph` - The reasoning graph as a serde_json::Value
/// * `failure_modes` - List of failure mode strings
///
/// # Returns
/// * Map of node_id -> list of failure modes attributed to that node
pub fn localize_failures_internal(
    merged_graph: &serde_json::Value,
    failure_modes: &[String],
) -> HashMap<usize, Vec<String>> {
    let mut node_failure_motifs: HashMap<usize, Vec<String>> = HashMap::new();

    // Build keyword lookup
    let keyword_map: HashMap<&str, &[&str]> = FAILURE_KEYWORDS.iter().cloned().collect();

    for fm in failure_modes {
        let fm_lower = fm.to_lowercase();

        // Find which categories this failure mode touches
        let mut touched_categories: Vec<&str> = Vec::new();
        for (cat, keywords) in FAILURE_KEYWORDS {
            if keywords.iter().any(|kw| fm_lower.contains(kw)) {
                touched_categories.push(cat);
            }
        }

        // Find nodes whose labels match the touched categories
        if let Some(node_labels) = merged_graph.get("node_labels") {
            if let Some(obj) = node_labels.as_object() {
                for (nid_str, label_val) in obj {
                    let nid: usize = match nid_str.parse() {
                        Ok(n) => n,
                        Err(_) => continue,
                    };

                    // Skip root node (node 0)
                    if nid == 0 {
                        continue;
                    }

                    let label = match label_val.as_str() {
                        Some(s) => s.to_lowercase(),
                        None => continue,
                    };

                    // Check if label matches any touched category keywords
                    for cat in &touched_categories {
                        if let Some(keywords) = keyword_map.get(cat) {
                            if keywords.iter().any(|kw| label.contains(kw)) {
                                node_failure_motifs.entry(nid).or_default().push(fm.clone());
                                break; // Only add once per node per failure mode
                            }
                        }
                    }
                }
            }
        }
    }

    // Fallback: attach to leaf nodes if no keyword matches
    if node_failure_motifs.is_empty() && !failure_modes.is_empty() {
        let leaf_nodes = find_leaf_nodes(merged_graph);
        for leaf in leaf_nodes.into_iter().take(3) {
            node_failure_motifs.insert(leaf, failure_modes.to_vec());
        }
    }

    node_failure_motifs
}

/// Find leaf nodes (nodes with out-degree 0) in a reasoning graph.
fn find_leaf_nodes(graph: &serde_json::Value) -> Vec<usize> {
    let mut out_degree: HashMap<usize, usize> = HashMap::new();

    // Count outgoing edges
    if let Some(edges) = graph.get("edges") {
        if let Some(arr) = edges.as_array() {
            for edge in arr {
                if let Some(edge_arr) = edge.as_array() {
                    if edge_arr.len() >= 2 {
                        if let Some(u) = edge_arr[0].as_u64() {
                            *out_degree.entry(u as usize).or_insert(0) += 1;
                        }
                    }
                }
            }
        }
    }

    // Find nodes with out_degree 0 (excluding node 0)
    let num_nodes = graph.get("num_nodes").and_then(|v| v.as_u64()).unwrap_or(0) as usize;

    (1..num_nodes)
        .filter(|n| out_degree.get(n).copied().unwrap_or(0) == 0)
        .collect()
}

// ---------------------------------------------------------------------------
// PyO3 Bridge Functions (JSON-at-boundary pattern)
// ---------------------------------------------------------------------------

/// Mine structural motifs from enriched trace database.
///
/// Python: `from anomalon_core import mine_motifs_rs`
///
/// # Arguments
/// * `trace_path` - Path to the unified_oe_trace.jsonl file
///
/// # Returns
/// JSON string containing:
/// - `motif_counts`: {failure_mode: count}
/// - `graph_motifs`: {topology_signature: GraphMotifData}
/// - `trace_count`: total traces scanned
/// - `fail_count`: traces with at least one failure mode
#[pyfunction]
pub fn mine_motifs_rs(trace_path: &str) -> PyResult<String> {
    let path = Path::new(trace_path);
    let result = mine_motifs_internal(path);

    serde_json::to_string(&result)
        .map_err(|e| PyRuntimeError::new_err(format!("Failed to serialize mining result: {}", e)))
}

/// Localize failures to specific nodes in a reasoning graph.
///
/// Python: `from anomalon_core import localize_failures_rs`
///
/// # Arguments
/// * `merged_graph_json` - JSON string of the reasoning graph
/// * `failure_modes` - List of failure mode strings
///
/// # Returns
/// JSON string containing {node_id: [failure_modes]}
#[pyfunction]
pub fn localize_failures_rs(
    merged_graph_json: &str,
    failure_modes: Vec<String>,
) -> PyResult<String> {
    let graph: serde_json::Value = serde_json::from_str(merged_graph_json)
        .map_err(|e| PyValueError::new_err(format!("Invalid graph JSON: {}", e)))?;

    let result = localize_failures_internal(&graph, &failure_modes);

    // Convert HashMap<usize, Vec<String>> to HashMap<String, Vec<String>> for JSON
    let string_keyed: HashMap<String, Vec<String>> = result
        .into_iter()
        .map(|(k, v)| (k.to_string(), v))
        .collect();

    serde_json::to_string(&string_keyed).map_err(|e| {
        PyRuntimeError::new_err(format!("Failed to serialize localization result: {}", e))
    })
}

// ---------------------------------------------------------------------------
// PyO3 PyClass wrapper for GraphMotifData (for direct Python access)
// ---------------------------------------------------------------------------

/// Python-facing GraphMotifData class.
///
/// Provides direct attribute access to graph motif statistics.
#[pyclass(name = "GraphMotifData")]
#[derive(Clone)]
pub struct PyGraphMotifData {
    #[pyo3(get)]
    pub count: usize,
    #[pyo3(get)]
    pub failure_modes: Vec<String>,
    #[pyo3(get)]
    pub total_purity: f64,
    #[pyo3(get)]
    pub topology: String,
    #[pyo3(get)]
    pub example_node_labels: HashMap<String, String>,
}

#[pymethods]
impl PyGraphMotifData {
    #[new]
    fn new(
        count: usize,
        failure_modes: Vec<String>,
        total_purity: f64,
        topology: String,
        example_node_labels: HashMap<String, String>,
    ) -> Self {
        Self {
            count,
            failure_modes,
            total_purity,
            topology,
            example_node_labels,
        }
    }

    /// Average purity across all occurrences.
    #[getter]
    fn avg_purity(&self) -> f64 {
        if self.count == 0 {
            0.0
        } else {
            self.total_purity / self.count as f64
        }
    }

    fn __repr__(&self) -> String {
        format!(
            "GraphMotifData(count={}, topology='{}', avg_purity={:.4})",
            self.count,
            self.topology,
            self.avg_purity()
        )
    }
}

// ---------------------------------------------------------------------------
// Module Registration
// ---------------------------------------------------------------------------

/// Register motif mining PyO3 types and functions with the module.
pub fn register(m: &Bound<'_, pyo3::types::PyModule>) -> PyResult<()> {
    m.add_class::<PyGraphMotifData>()?;
    m.add_function(pyo3::wrap_pyfunction!(mine_motifs_rs, m)?)?;
    m.add_function(pyo3::wrap_pyfunction!(localize_failures_rs, m)?)?;
    Ok(())
}

// ---------------------------------------------------------------------------
// Tests
// ---------------------------------------------------------------------------

#[cfg(test)]
mod tests {
    use super::*;
    use std::io::Write;
    use tempfile::NamedTempFile;

    #[test]
    fn test_parse_valid_jsonl_line() {
        let json_line = r#"{"verdict": {"failure_modes": ["H^2 formal bound violation"]}, "reasoning_graph": {"topology": "linear", "num_nodes": 3, "edges": [[0,1],[1,2]], "branch_points": [], "merge_points": [], "dead_ends": []}, "sbe": {"purity": 0.85}}"#;

        let entry: serde_json::Value = serde_json::from_str(json_line).unwrap();
        let failure_modes = extract_failure_modes(&entry);

        assert_eq!(failure_modes, vec!["H^2 formal bound violation"]);
    }

    #[test]
    fn test_handle_malformed_json_gracefully() {
        // Create a temp file with one valid and one invalid line
        let mut file = NamedTempFile::new().unwrap();
        writeln!(file, r#"{{"verdict": {{"failure_modes": ["test_fail"]}}}}"#).unwrap();
        writeln!(file, "this is not valid json").unwrap();
        writeln!(
            file,
            r#"{{"verdict": {{"failure_modes": ["another_fail"]}}}}"#
        )
        .unwrap();

        let result = mine_motifs_internal(file.path());

        // Should have processed 3 lines (counting invalid as a line), found 2 with failures
        assert_eq!(result.trace_count, 3);
        assert_eq!(result.fail_count, 2);
        assert_eq!(result.motif_counts.get("test_fail"), Some(&1));
        assert_eq!(result.motif_counts.get("another_fail"), Some(&1));
    }

    #[test]
    fn test_motif_counting_matches_expected() {
        let mut file = NamedTempFile::new().unwrap();
        // Write 3 traces with same failure mode
        for _ in 0..3 {
            writeln!(
                file,
                r#"{{"verdict": {{"failure_modes": ["incomplete_proof"]}}}}"#
            )
            .unwrap();
        }
        // Write 2 traces with different failure mode
        for _ in 0..2 {
            writeln!(
                file,
                r#"{{"verdict": {{"failure_modes": ["syntax_error"]}}}}"#
            )
            .unwrap();
        }

        let result = mine_motifs_internal(file.path());

        assert_eq!(result.trace_count, 5);
        assert_eq!(result.fail_count, 5);
        assert_eq!(result.motif_counts.get("incomplete_proof"), Some(&3));
        assert_eq!(result.motif_counts.get("syntax_error"), Some(&2));
    }

    #[test]
    fn test_graph_motif_extraction() {
        let mut file = NamedTempFile::new().unwrap();
        let json = r#"{"verdict": {"failure_modes": ["sign_error"]}, "reasoning_graph": {"topology": "branching_dag", "num_nodes": 5, "edges": [[0,1],[0,2],[1,3],[2,3]], "branch_points": [0], "merge_points": [3], "dead_ends": []}, "sbe": {"purity": 0.75}}"#;
        writeln!(file, "{}", json).unwrap();

        let result = mine_motifs_internal(file.path());

        assert_eq!(result.graph_motifs.len(), 1);
        let sig = "branching_dag:n5:e4:b1:m1:d0";
        assert!(result.graph_motifs.contains_key(sig));

        let motif = result.graph_motifs.get(sig).unwrap();
        assert_eq!(motif.count, 1);
        assert_eq!(motif.topology, "branching_dag");
        assert!((motif.total_purity - 0.75).abs() < 1e-10);
    }

    #[test]
    fn test_failure_localization_keyword_matching() {
        let graph_json = r#"{
            "num_nodes": 4,
            "edges": [[0,1],[1,2],[2,3]],
            "node_labels": {
                "0": "root",
                "1": "Define hamiltonian operator",
                "2": "Compute partition function",
                "3": "Check sign parity"
            }
        }"#;
        let graph: serde_json::Value = serde_json::from_str(graph_json).unwrap();
        let failure_modes = vec!["sign problem detected".to_string()];

        let result = localize_failures_internal(&graph, &failure_modes);

        // Node 3 should match because its label contains "sign" and "parity"
        assert!(result.contains_key(&3));
        assert_eq!(result.get(&3).unwrap(), &["sign problem detected"]);
    }

    #[test]
    fn test_empty_trace_file_returns_empty_results() {
        let file = NamedTempFile::new().unwrap();
        let result = mine_motifs_internal(file.path());

        assert_eq!(result.trace_count, 0);
        assert_eq!(result.fail_count, 0);
        assert!(result.motif_counts.is_empty());
        assert!(result.graph_motifs.is_empty());
    }

    #[test]
    fn test_missing_trace_file_returns_empty_results() {
        let result = mine_motifs_internal(Path::new("/nonexistent/path/trace.jsonl"));

        assert_eq!(result.trace_count, 0);
        assert_eq!(result.fail_count, 0);
        assert!(result.motif_counts.is_empty());
        assert!(result.graph_motifs.is_empty());
    }

    #[test]
    fn test_fallback_failure_mode_extraction() {
        // Test top-level failure_modes when verdict.failure_modes is missing
        let json = r#"{"failure_modes": ["top_level_fail"]}"#;
        let entry: serde_json::Value = serde_json::from_str(json).unwrap();
        let modes = extract_failure_modes(&entry);
        assert_eq!(modes, vec!["top_level_fail"]);
    }

    #[test]
    fn test_leaf_node_fallback_localization() {
        let graph_json = r#"{
            "num_nodes": 3,
            "edges": [[0,1],[1,2]],
            "node_labels": {
                "0": "root",
                "1": "middle step",
                "2": "final conclusion"
            }
        }"#;
        let graph: serde_json::Value = serde_json::from_str(graph_json).unwrap();
        // Use a failure mode that won't match any keywords
        let failure_modes = vec!["xyzzy_failure".to_string()];

        let result = localize_failures_internal(&graph, &failure_modes);

        // Should fall back to leaf node (node 2)
        assert!(result.contains_key(&2));
    }

    #[test]
    fn test_build_topology_signature() {
        let rg_json = r#"{
            "topology": "linear",
            "num_nodes": 4,
            "edges": [[0,1],[1,2],[2,3]],
            "branch_points": [],
            "merge_points": [],
            "dead_ends": [3]
        }"#;
        let rg: serde_json::Value = serde_json::from_str(rg_json).unwrap();

        let sig = build_topology_signature(&rg);
        assert_eq!(sig, "linear:n4:e3:b0:m0:d1");
    }

    #[test]
    fn test_py_graph_motif_data_avg_purity() {
        let motif = PyGraphMotifData {
            count: 4,
            failure_modes: vec!["a".into(), "b".into()],
            total_purity: 3.2,
            topology: "linear".into(),
            example_node_labels: HashMap::new(),
        };

        assert!((motif.avg_purity() - 0.8).abs() < 1e-10);
    }

    #[test]
    fn test_py_graph_motif_data_zero_count() {
        let motif = PyGraphMotifData {
            count: 0,
            failure_modes: vec![],
            total_purity: 0.0,
            topology: "empty".into(),
            example_node_labels: HashMap::new(),
        };

        // Should not panic, should return 0.0
        assert_eq!(motif.avg_purity(), 0.0);
    }

    #[test]
    fn test_serialization_roundtrip() {
        let result = MotifMiningResult {
            motif_counts: [("fail_a".to_string(), 5), ("fail_b".to_string(), 3)]
                .into_iter()
                .collect(),
            graph_motifs: [(
                "linear:n3:e2:b0:m0:d1".to_string(),
                GraphMotifData {
                    count: 2,
                    failure_modes: vec!["fail_a".to_string()],
                    total_purity: 1.6,
                    topology: "linear".to_string(),
                    example_node_labels: HashMap::new(),
                },
            )]
            .into_iter()
            .collect(),
            trace_count: 10,
            fail_count: 8,
        };

        let json = serde_json::to_string(&result).unwrap();
        let restored: MotifMiningResult = serde_json::from_str(&json).unwrap();

        assert_eq!(restored.trace_count, 10);
        assert_eq!(restored.fail_count, 8);
        assert_eq!(restored.motif_counts.get("fail_a"), Some(&5));
    }
}
