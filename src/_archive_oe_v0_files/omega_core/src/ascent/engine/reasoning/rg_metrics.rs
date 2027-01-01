//! --- yaml
//! title: rg_metrics
//! file_name: rg_metrics.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/engine/reasoning/rg_metrics.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Renormalization Group (RG) Flow Telemetry
//! substrate: Rust
//! engine: reasoning
//! content_hash: 627b58d4def593d72e48b0ecb850a942684a18a1f830863347b596ccfea3fde1
//! version: 3
//! ---
//!
//! # RG Flow Metrics (Architecture Space Telemetry)
//!
//! Tracks the dynamical system of the Omega Engine as it navigates "Architecture Space".
//! Just as Renormalization Group (RG) flows describe how a theory changes under coarse-graining,
//! this telemetry tracks how the Tower architecture changes under repeated Lambda applications.
//!
//! `T -> R(T)` is equivalent to `Tower -> Lambda(Tower)`.

use crate::ascent::theory::ontology::lambda_health_guard::TowerHealth;
use std::collections::HashMap;

/// Computes the longest dependency chain (depth) in a DAG given as covering edges.
///
/// Uses memoised DFS over the adjacency structure. For a DAG with N nodes and E edges
/// this is O(N + E). Returns 0 for an empty graph.
pub fn compute_max_dependency_depth(nodes: &[String], edges: &[(String, String)]) -> usize {
    if nodes.is_empty() {
        return 0;
    }

    // Build adjacency list: source -> [target]
    let mut adj: HashMap<&str, Vec<&str>> = HashMap::new();
    edges
        .iter()
        .for_each(|(src, tgt)| adj.entry(src.as_str()).or_default().push(tgt.as_str()));

    // Memoised longest-path from each node
    let mut memo: HashMap<&str, usize> = HashMap::new();

    fn dfs<'a>(
        node: &'a str,
        adj: &HashMap<&str, Vec<&'a str>>,
        memo: &mut HashMap<&'a str, usize>,
    ) -> usize {
        if let Some(&d) = memo.get(node) {
            return d;
        }
        let depth = match adj.get(node) {
            Some(children) => {
                children
                    .iter()
                    .map(|child| dfs(child, adj, memo))
                    .max()
                    .unwrap_or(0)
                    + 1
            }
            None => 1, // leaf
        };
        memo.insert(node, depth);
        depth
    }

    nodes
        .iter()
        .map(|n| dfs(n.as_str(), &adj, &mut memo))
        .max()
        .unwrap_or(0)
}

/// Computes the longest dependency chain from a single node in a `HashMap<u32, Vec<u32>>` adjacency list.
///
/// Used by Pontius Pilate's audit where the operad graph is keyed by numeric lambda ID.
/// Returns depth starting from `start_id` (1 for a leaf, N for an N-node chain).
pub fn compute_depth_from_node(graph: &HashMap<u32, Vec<u32>>, start_id: u32) -> usize {
    fn dfs_u32(node: u32, graph: &HashMap<u32, Vec<u32>>, memo: &mut HashMap<u32, usize>) -> usize {
        if let Some(&d) = memo.get(&node) {
            return d;
        }
        let depth = match graph.get(&node) {
            Some(children) if !children.is_empty() => {
                children
                    .iter()
                    .map(|&child| dfs_u32(child, graph, memo))
                    .max()
                    .unwrap_or(0)
                    + 1
            }
            _ => 1, // leaf or absent node
        };
        memo.insert(node, depth);
        depth
    }

    let mut memo = HashMap::new();
    dfs_u32(start_id, graph, &mut memo)
}

/// Scale-independent entropy: H = log(|E| + 1)
/// Calculates the topological complexity/chaos of the current RG state.
pub fn compute_tower_entropy(estimated_edge_count: usize) -> f64 {
    if estimated_edge_count == 0 {
        return 0.0;
    }
    // Entropic scaling under Renormalization
    (estimated_edge_count as f64 + 1.0).ln() * 0.5
}

/// Invocation ratio: R = total_lambdas / active_core_generators
/// Represents the extent of Coarse-Graining in the RG flow.
/// A higher ratio means the system is reusing deep categorical primitives efficiently
/// (the theory is maximally compressed at this scale).
pub fn compute_generator_compression_ratio(total_lambdas: usize, active_generators: usize) -> f64 {
    if active_generators == 0 {
        return 1.0;
    }
    (total_lambdas as f64) / (active_generators as f64)
}

/// Holonomy drift: measures gauge discrepancy along a topological loop.
/// If an architecture traverses a loop in design space (adding and removing features),
/// does it return cleanly to its initial state, or has the global state shifted?
pub fn compute_holonomy_drift(initial_state_hash: u64, loop_state_hash: u64) -> f64 {
    // A simplified metric: bitwise distance between the Coinductive Signatures
    let diff = initial_state_hash ^ loop_state_hash;
    let distance = diff.count_ones() as f64;
    distance / 64.0 // Normalized 0.0 to 1.0
}

/// L1 coboundary residual: ε_δ = |δf|_1
/// The core physical tension metric. In topological terms, measures the failure
/// of local patches to agree globally.
pub fn compute_coboundary_residual(unresolved_invariants: usize, total_nodes: usize) -> f64 {
    if total_nodes == 0 {
        return 0.0;
    }
    (unresolved_invariants as f64) / (total_nodes as f64)
}

/// Speed of stabilization: C = |state_t+1 - state_t|
/// Identifies proximity to an RG Stable Fixed Point.
/// Near a fixed point (a "Diamond" architecture), the flow linearizes and slows down.
pub fn compute_convergence_rate(delta_loc: usize, time_step: f64) -> f64 {
    if time_step <= 0.0 {
        return 0.0;
    }
    (delta_loc as f64) / time_step
}

/// Emits the unified RG Flow Telemetry struct (`TowerHealth`) required by Pontius Pilate.
pub fn collect_rg_telemetry(
    total_loc: usize,
    total_lambdas: usize,
    active_generators: usize,
    estimated_edges: usize,
    unresolved_invariants: usize,
    initial_hash: u64,
    current_hash: u64,
    delta_loc: usize,
    time_step: f64,
    graph_nodes: &[String],
    graph_edges: &[(String, String)],
) -> TowerHealth {
    TowerHealth {
        coboundary_residual: compute_coboundary_residual(unresolved_invariants, total_lambdas),
        tower_entropy: compute_tower_entropy(estimated_edges),
        max_dependency_depth: compute_max_dependency_depth(graph_nodes, graph_edges),
        holonomy_drift: compute_holonomy_drift(initial_hash, current_hash),
        generator_compression_ratio: compute_generator_compression_ratio(
            total_lambdas,
            active_generators,
        ),
        convergence_rate: compute_convergence_rate(delta_loc, time_step),
        overall_lambda_utilization: if total_loc > 0 {
            (active_generators as f64) / (total_lambdas as f64)
        } else {
            0.0
        },
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    // --- compute_max_dependency_depth ---

    #[test]
    fn test_depth_empty_graph() {
        assert_eq!(compute_max_dependency_depth(&[], &[]), 0);
    }

    #[test]
    fn test_depth_single_node() {
        let nodes = vec!["A".to_string()];
        assert_eq!(compute_max_dependency_depth(&nodes, &[]), 1);
    }

    #[test]
    fn test_depth_linear_chain() {
        // A -> B -> C -> D  =>  depth = 4
        let nodes: Vec<String> = ["A", "B", "C", "D"].iter().map(|s| s.to_string()).collect();
        let edges = vec![
            ("A".to_string(), "B".to_string()),
            ("B".to_string(), "C".to_string()),
            ("C".to_string(), "D".to_string()),
        ];
        assert_eq!(compute_max_dependency_depth(&nodes, &edges), 4);
    }

    #[test]
    fn test_depth_diamond_dag() {
        //   A
        //  / \
        // B   C
        //  \ /
        //   D
        // Longest path: A->B->D or A->C->D = depth 3
        let nodes: Vec<String> = ["A", "B", "C", "D"].iter().map(|s| s.to_string()).collect();
        let edges = vec![
            ("A".to_string(), "B".to_string()),
            ("A".to_string(), "C".to_string()),
            ("B".to_string(), "D".to_string()),
            ("C".to_string(), "D".to_string()),
        ];
        assert_eq!(compute_max_dependency_depth(&nodes, &edges), 3);
    }

    #[test]
    fn test_depth_disconnected_components() {
        // Component 1: A -> B (depth 2)
        // Component 2: C -> D -> E (depth 3)
        let nodes: Vec<String> = ["A", "B", "C", "D", "E"]
            .iter()
            .map(|s| s.to_string())
            .collect();
        let edges = vec![
            ("A".to_string(), "B".to_string()),
            ("C".to_string(), "D".to_string()),
            ("D".to_string(), "E".to_string()),
        ];
        assert_eq!(compute_max_dependency_depth(&nodes, &edges), 3);
    }

    #[test]
    fn test_depth_wide_tree() {
        // A -> B, A -> C, A -> D  => depth 2
        let nodes: Vec<String> = ["A", "B", "C", "D"].iter().map(|s| s.to_string()).collect();
        let edges = vec![
            ("A".to_string(), "B".to_string()),
            ("A".to_string(), "C".to_string()),
            ("A".to_string(), "D".to_string()),
        ];
        assert_eq!(compute_max_dependency_depth(&nodes, &edges), 2);
    }

    // --- compute_depth_from_node (u32 adjacency list) ---

    #[test]
    fn test_u32_depth_leaf() {
        let graph: HashMap<u32, Vec<u32>> = HashMap::new();
        assert_eq!(compute_depth_from_node(&graph, 1), 1);
    }

    #[test]
    fn test_u32_depth_chain() {
        // 1 -> 2 -> 3
        let mut graph: HashMap<u32, Vec<u32>> = HashMap::new();
        graph.insert(1, vec![2]);
        graph.insert(2, vec![3]);
        assert_eq!(compute_depth_from_node(&graph, 1), 3);
    }

    #[test]
    fn test_u32_depth_diamond() {
        // 1 -> 2, 1 -> 3, 2 -> 4, 3 -> 4
        let mut graph: HashMap<u32, Vec<u32>> = HashMap::new();
        graph.insert(1, vec![2, 3]);
        graph.insert(2, vec![4]);
        graph.insert(3, vec![4]);
        assert_eq!(compute_depth_from_node(&graph, 1), 3);
    }

    #[test]
    fn test_u32_depth_from_middle() {
        // 1 -> 2 -> 3, start from 2 => depth 2
        let mut graph: HashMap<u32, Vec<u32>> = HashMap::new();
        graph.insert(1, vec![2]);
        graph.insert(2, vec![3]);
        assert_eq!(compute_depth_from_node(&graph, 2), 2);
    }

    // --- compute_tower_entropy ---

    #[test]
    fn test_entropy_zero_edges() {
        assert!((compute_tower_entropy(0) - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_entropy_positive_edges() {
        let h = compute_tower_entropy(100);
        assert!(h > 0.0);
        // H = ln(101) * 0.5 ≈ 2.308
        assert!((h - (101.0_f64.ln() * 0.5)).abs() < 1e-10);
    }

    #[test]
    fn test_entropy_monotonic() {
        let h1 = compute_tower_entropy(10);
        let h2 = compute_tower_entropy(100);
        assert!(h2 > h1, "entropy should increase with edge count");
    }

    // --- compute_generator_compression_ratio ---

    #[test]
    fn test_compression_ratio_zero_generators() {
        assert!((compute_generator_compression_ratio(100, 0) - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_compression_ratio_equal() {
        assert!((compute_generator_compression_ratio(10, 10) - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_compression_ratio_high() {
        // 100 lambdas / 5 generators = 20x compression
        assert!((compute_generator_compression_ratio(100, 5) - 20.0).abs() < 1e-10);
    }

    // --- compute_holonomy_drift ---

    #[test]
    fn test_holonomy_drift_identical() {
        assert!((compute_holonomy_drift(42, 42) - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_holonomy_drift_all_bits_differ() {
        // All 64 bits flipped
        assert!((compute_holonomy_drift(0, u64::MAX) - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_holonomy_drift_bounded() {
        let d = compute_holonomy_drift(0xDEAD_BEEF, 0xCAFE_BABE);
        assert!(d >= 0.0 && d <= 1.0);
    }

    // --- compute_coboundary_residual ---

    #[test]
    fn test_coboundary_residual_zero() {
        assert!((compute_coboundary_residual(0, 100) - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_coboundary_residual_all_unresolved() {
        assert!((compute_coboundary_residual(100, 100) - 1.0).abs() < 1e-15);
    }

    #[test]
    fn test_coboundary_residual_empty() {
        assert!((compute_coboundary_residual(0, 0) - 0.0).abs() < 1e-15);
    }

    // --- compute_convergence_rate ---

    #[test]
    fn test_convergence_rate_zero_delta() {
        assert!((compute_convergence_rate(0, 1.0) - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_convergence_rate_zero_time() {
        assert!((compute_convergence_rate(100, 0.0) - 0.0).abs() < 1e-15);
    }

    #[test]
    fn test_convergence_rate_normal() {
        // 50 LOC changed in 2.0 time units = 25.0
        assert!((compute_convergence_rate(50, 2.0) - 25.0).abs() < 1e-10);
    }

    // --- collect_rg_telemetry ---

    #[test]
    fn test_telemetry_integration() {
        let nodes: Vec<String> = ["A", "B", "C"].iter().map(|s| s.to_string()).collect();
        let edges = vec![
            ("A".to_string(), "B".to_string()),
            ("B".to_string(), "C".to_string()),
        ];
        let health =
            collect_rg_telemetry(1000, 50, 10, 45, 5, 0xABCD, 0xABCD, 20, 1.0, &nodes, &edges);
        assert_eq!(health.max_dependency_depth, 3);
        assert!((health.coboundary_residual - 0.1).abs() < 1e-10); // 5/50
        assert!((health.holonomy_drift - 0.0).abs() < 1e-15); // same hash
        assert!((health.generator_compression_ratio - 5.0).abs() < 1e-10); // 50/10
        assert!((health.convergence_rate - 20.0).abs() < 1e-10); // 20/1.0
    }
}
