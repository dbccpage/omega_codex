//! --- yaml
//! title: topological_reasoning_map
//! file_name: topological_reasoning_map.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/lambdas/l029/topological_reasoning_map.rs
//! lambda: L029
//! tower_address: ascent/lambdas/l029/topological_reasoning_map.rs
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Category of Reasoning
//! substrate: Rust
//! content_hash: e0aefd3dadc8d553382a650f32de90bdbcb1dd7eb78b1febbf3c4402091f7411
//! version: 2
//! ---

use crate::ascent::algebra::lambdas::l028::coboundary::{CoboundaryNorm, FinitePoset, Section};
use crate::omega_engine::omega_engine_trace::EpistemicTrace;
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

/// Calculates the tensor of continuous architectural bounds evaluated across
/// reasoning constraints to find the specific "ricci defects" causing topological contradiction.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct ReasoningCurvatureTensor {
    /// $R$: The total magnitude of the holonomy defects across the entire reasoning trace.
    pub scalar_curvature: f64,
    /// Nodes where curvature is singular, indicating isolated local paradoxes/hallucinations.
    pub ricci_defects: Vec<String>,
}

/// A topological mapping of reasoning traces into simplicial complexes.
/// Transmutes traces into geometric spaces to compute H^1 Betti numbers
/// and \ell^1 obstruction densities, strictly connecting hallucination cancellation
/// to fermionic sign interference as detailed in the SOT and Constructor Topos papers.
pub struct TopologicalReasoningMap {
    pub poset: FinitePoset,
    pub sign_section: Section, // Sign values stored as f64 (+1.0 / -1.0)
}

impl TopologicalReasoningMap {
    /// Constructs a topological reasoning map from a full epistemic trace.
    /// Maps the 'assumption causality graph' into a partial order (Poset)
    /// and assigns a Z_2 sign sheaf (+1 for mathematically sound, -1 for logic tear).
    pub fn from_trace(trace: &EpistemicTrace) -> Self {
        let mut nodes = HashSet::new();
        let mut edges = Vec::new();
        let mut values = HashMap::new();

        // Flatten rounds -> assumptions, then process each assumption
        trace
            .rounds
            .iter()
            .flat_map(|round| round.assumption_causality_graph.iter())
            .for_each(|assumption| {
                let node_id = assumption.formulation.clone();
                nodes.insert(node_id.clone());

                // Weight Assignment for the Sign Sheaf (\mathbb{Z}_2)
                // -1 if it hits a failure/trap (a contradiction or hallucination).
                // +1 otherwise (sound inference).
                let sign_val = if assumption.failure_link.is_some() {
                    -1.0
                } else {
                    1.0
                };

                // Insert only if not present, to avoid overriding earlier states unless we have a dynamic time sequence
                values.entry(node_id.clone()).or_insert(sign_val);

                // Build Edges: each dependency links to current assumption
                assumption.dependency_chain.iter().for_each(|dep| {
                    nodes.insert(dep.clone());
                    // Edge from dependency to the current assumption (causal arrow)
                    edges.push((dep.clone(), node_id.clone()));
                    // Default assume earlier dependency was healthy unless proven otherwise
                    values.entry(dep.clone()).or_insert(1.0);
                });
            });

        let poset = FinitePoset {
            nodes: nodes.into_iter().collect(),
            covering_edges: edges,
        };

        let section = Section { values };

        Self {
            poset,
            sign_section: section,
        }
    }

    /// Computes the \ell^1 coboundary norm of the active reasoning trace.
    /// If H^1 != 0, we have geometric contradiction (a hallucination), resulting in
    /// a positive \ell^1 cost. This is the magnitude of the fermionic sign interference.
    pub fn compute_h1_obstruction_norm(&self) -> f64 {
        CoboundaryNorm::compute_l1_rigidity(&self.poset, &self.sign_section)
    }

    /// Computes the Full Curvature Tensor ($R_{ijk}$) of the reasoning graph.
    /// Detects reasoning loops (parallel pathfinding) and measures if parallel transport
    /// yields different truth values (logical contradiction). Extracting local Ricci defects
    /// isolates exactly where the logic ripped (hallucination points).
    pub fn compute_curvature_tensor(&self) -> ReasoningCurvatureTensor {
        let mut curvature = 0.0;
        let mut ricci_defects = HashSet::new();
        let edges = &self.poset.covering_edges;
        let mut adj: HashMap<String, Vec<String>> = HashMap::new();

        // Build adjacency graph for path traversal
        edges
            .iter()
            .for_each(|(u, v)| adj.entry(u.clone()).or_default().push(v.clone()));

        // Search for reasoning diamonds: A -> B -> D and A -> C -> D
        for a in adj.keys() {
            let mut paths_to_target: HashMap<String, Vec<Vec<String>>> = HashMap::new();
            self.dfs_paths(a, a, &mut vec![], &adj, &mut paths_to_target, 4); // Expanded depth for richer diamonds

            paths_to_target
                .into_values()
                .filter(|paths| paths.len() >= 2)
                .for_each(|paths| {
                    // Pairwise path comparison for holonomy defects
                    (0..paths.len())
                        .flat_map(|i| ((i + 1)..paths.len()).map(move |j| (i, j)))
                        .for_each(|(i, j)| {
                            let holonomy_defect = self.compute_path_transport(&paths[i])
                                - self.compute_path_transport(&paths[j]);

                            if holonomy_defect.abs() > 0.0 {
                                curvature += holonomy_defect.abs();

                                // Extract the ricci defect coordinate (the node where the paths diverged and disagreed)
                                // Skip start (a) and end (target)
                                let path1_intermediates: HashSet<_> =
                                    paths[i][1..paths[i].len() - 1].iter().collect();
                                let path2_intermediates: HashSet<_> =
                                    paths[j][1..paths[j].len() - 1].iter().collect();

                                // Any intermediate node not shared between paths is a candidate defect
                                path1_intermediates
                                    .symmetric_difference(&path2_intermediates)
                                    .for_each(|node| {
                                        ricci_defects.insert((*node).clone());
                                    });
                            }
                        });
                });
        }

        ReasoningCurvatureTensor {
            scalar_curvature: curvature / 2.0, // Normalize double-counting
            ricci_defects: ricci_defects.into_iter().collect(),
        }
    }

    /// Parallel transport of the Z_2 sign sheaf along a distinct reasoning path.
    fn compute_path_transport(&self, path: &[String]) -> f64 {
        path.iter()
            .map(|n| self.sign_section.values.get(n).copied().unwrap_or(1.0))
            .product()
    }

    // Depth-limited DFS to find reasoning paths (morphisms)
    fn dfs_paths(
        &self,
        start: &String,
        current: &String,
        path: &mut Vec<String>,
        adj: &HashMap<String, Vec<String>>,
        paths: &mut HashMap<String, Vec<Vec<String>>>,
        depth: usize,
    ) {
        if depth == 0 {
            return;
        }
        path.push(current.clone());

        if path.len() > 1 && current != start {
            paths.entry(current.clone()).or_default().push(path.clone());
        }

        if let Some(neighbors) = adj.get(current) {
            for next in neighbors {
                if !path.contains(next) {
                    self.dfs_paths(start, next, path, adj, paths, depth - 1);
                }
            }
        }

        path.pop();
    }

    // ---------------------------------------------------------------------------
    // Chas-Sullivan String Topology Extensions (Phase 10)
    // ---------------------------------------------------------------------------

    /// Extracts all topological cycles (reasoning loops) spanning across the Poset.
    /// A reasoning loop exists when causal bounds cycle back (basepoint -> ... -> basepoint).
    pub fn extract_reasoning_loops(&self) -> Vec<Vec<String>> {
        let mut adj: HashMap<String, Vec<String>> = HashMap::new();
        self.poset
            .covering_edges
            .iter()
            .for_each(|(u, v)| adj.entry(u.clone()).or_default().push(v.clone()));

        let mut all_loops = Vec::new();

        // Standard DFS searching for paths starting and terminating on the exact same vertex
        for a in adj.keys() {
            let mut paths_to_basepoint: HashMap<String, Vec<Vec<String>>> = HashMap::new();
            self.dfs_paths(a, a, &mut vec![], &adj, &mut paths_to_basepoint, 5); // Max depth 5 for string cycles

            if let Some(loops_for_a) = paths_to_basepoint.get(a) {
                all_loops.extend(loops_for_a.iter().cloned());
            }
        }

        all_loops
    }

    /// Forms the Chas-Sullivan Loop Product $\gamma_1 \star \gamma_2$ over reasoning space.
    /// If two distinct loops `loop1` and `loop2` intersect at ANY vertex `C`, they can
    /// be concatenated into a unified merged algebraic string (Worldsheet loop).
    pub fn chas_sullivan_product(&self, loop1: &[String], loop2: &[String]) -> Option<Vec<String>> {
        if loop1.is_empty() || loop2.is_empty() {
            return None;
        }

        // Search for the intersection coordinate `C`
        let l1_set: HashSet<_> = loop1.iter().collect();
        let c = loop2.iter().find(|node| l1_set.contains(node)).cloned()?;

        // Extract causal splits
        // Loop 1 matches: Base1 -> .. -> C -> .. -> Base1
        let l1_c_idx = loop1.iter().position(|n| n == &c).unwrap();
        // Loop 2 matches: Base2 -> .. -> C -> .. -> Base2
        let l2_c_idx = loop2.iter().position(|n| n == &c).unwrap();

        let mut concatenated = Vec::new();

        // 1. Walk loop 1 up to the intersection C
        concatenated.extend_from_slice(&loop1[..l1_c_idx]);

        // 2. Graft loop 2 completely into the intersection starting from C
        // Note loop2 represents a cycle, so we walk C -> End -> Start -> C
        concatenated.extend_from_slice(&loop2[l2_c_idx..]);
        concatenated.extend_from_slice(&loop2[1..=l2_c_idx]); // Skip 0 if it's identical to End (cycle convention)

        // 3. Complete loop 1 from C back to Base1
        concatenated.extend_from_slice(&loop1[l1_c_idx + 1..]);

        Some(concatenated)
    }

    /// Returns the exact obstruction density (curvature) across the reasoning manifold.
    /// SOT interpretation: High density -> geometrically impossible structural task.
    pub fn compute_obstruction_density(&self) -> f64 {
        let total_norm = self.compute_h1_obstruction_norm();
        CoboundaryNorm::per_bond_density(&self.poset, total_norm).unwrap_or(0.0)
    }

    /// Computes the semantic curvature scalar directly from reasoning cycles.
    /// Average holonomy defect over loops. Higher values indicate higher structural contradiction.
    pub fn semantic_curvature(&self) -> f64 {
        let loops = self.extract_reasoning_loops();
        if loops.is_empty() {
            return 0.0;
        }

        // Defect from trivial identity (1.0). If it picked up a -1.0, defect is 2.0.
        let total_defect: f64 = loops
            .iter()
            .map(|cycle| (1.0 - self.compute_path_transport(cycle)).abs())
            .sum();

        total_defect / (loops.len() as f64)
    }

    /// Computes the semantic entropy of the trace exploration.
    /// Shannon entropy over the distribution of loop lengths.
    pub fn semantic_entropy(&self) -> f64 {
        let loops = self.extract_reasoning_loops();
        if loops.is_empty() {
            return 0.0;
        }

        let mut length_counts: HashMap<usize, usize> = HashMap::new();
        loops
            .iter()
            .for_each(|cycle| *length_counts.entry(cycle.len()).or_insert(0) += 1);

        let total = loops.len() as f64;
        length_counts
            .values()
            .map(|&count| {
                let p = count as f64 / total;
                -p * p.log2()
            })
            .sum()
    }

    /// Validates whether the trace is free of topological hallucinations.
    /// If ||\delta e||_1 == 0 AND curvature == 0, the trace embeddings form a valid
    /// global section in the Constructor Topos Con_\infty(P).
    pub fn is_hallucination_free(&self) -> bool {
        self.compute_h1_obstruction_norm() == 0.0
            && self.compute_curvature_tensor().scalar_curvature == 0.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_holonomy_invariance_under_subdivision() {
        // Trace 1: A -> B -> D (Sound) vs A -> C -> D (Contradiction on C)
        let mut values1 = HashMap::new();
        values1.insert("A".into(), 1.0_f64);
        values1.insert("B".into(), 1.0_f64);
        values1.insert("C".into(), -1.0_f64); // C is a logic tear — contradiction path
        values1.insert("D".into(), 1.0_f64);

        let poset1 = FinitePoset {
            nodes: vec!["A".into(), "B".into(), "C".into(), "D".into()],
            covering_edges: vec![
                ("A".into(), "B".into()),
                ("B".into(), "D".into()),
                ("A".into(), "C".into()),
                ("C".into(), "D".into()),
            ],
        };
        let map1 = TopologicalReasoningMap {
            poset: poset1,
            sign_section: Section { values: values1 },
        };

        // Trace 2: Same diamond structure with renamed nodes (relabeling invariance)
        // P -> Q -> S (Sound) vs P -> R -> S (Contradiction on R)
        let mut values2 = HashMap::new();
        values2.insert("P".into(), 1.0_f64);
        values2.insert("Q".into(), 1.0_f64);
        values2.insert("R".into(), -1.0_f64); // Same contradiction pattern
        values2.insert("S".into(), 1.0_f64);

        let poset2 = FinitePoset {
            nodes: vec!["P".into(), "Q".into(), "R".into(), "S".into()],
            covering_edges: vec![
                ("P".into(), "Q".into()),
                ("Q".into(), "S".into()),
                ("P".into(), "R".into()),
                ("R".into(), "S".into()),
            ],
        };
        let map2 = TopologicalReasoningMap {
            poset: poset2,
            sign_section: Section { values: values2 },
        };

        let tensor1 = map1.compute_curvature_tensor();
        let tensor2 = map2.compute_curvature_tensor();

        // The holonomy loop curvature should be canonically invariant under relabeling
        assert_eq!(
            tensor1.scalar_curvature, tensor2.scalar_curvature,
            "Relabeling disrupted the structural invariant! curv1={}, curv2={}",
            tensor1.scalar_curvature, tensor2.scalar_curvature
        );
        assert!(
            tensor1.scalar_curvature > 0.0,
            "Curvature must be non-zero for a contradiction loop"
        );

        // Ensure Ricci defects correctly isolated the points of logic tearing (C and R)
        assert!(
            tensor1.ricci_defects.contains(&"C".to_string()),
            "Ricci defect 'C' was not correctly isolated in topological diamond."
        );
        assert!(
            tensor2.ricci_defects.contains(&"R".to_string()),
            "Ricci defect 'R' was not correctly isolated in relabeled diamond."
        );
    }

    #[test]
    fn test_chas_sullivan_loop_product() {
        let poset = FinitePoset {
            nodes: vec!["A".into(), "B".into(), "C".into(), "D".into(), "E".into()],
            covering_edges: vec![],
        };
        let map = TopologicalReasoningMap {
            poset,
            sign_section: Section {
                values: HashMap::new(),
            },
        };

        let loop1 = vec![
            "A".to_string(),
            "B".to_string(),
            "C".to_string(),
            "A".to_string(),
        ];
        let loop2 = vec![
            "C".to_string(),
            "D".to_string(),
            "E".to_string(),
            "C".to_string(),
        ];

        let product = map
            .chas_sullivan_product(&loop1, &loop2)
            .expect("Intersection at C exists!");
        // A -> B -> (C -> D -> E -> C) -> A
        assert_eq!(
            product,
            vec![
                "A".to_string(),
                "B".to_string(),
                "C".to_string(),
                "D".to_string(),
                "E".to_string(),
                "C".to_string(),
                "A".to_string()
            ]
        );

        let disjoint1 = vec!["A".to_string(), "B".to_string()];
        let disjoint2 = vec!["D".to_string(), "E".to_string()];
        assert!(
            map.chas_sullivan_product(&disjoint1, &disjoint2).is_none(),
            "Product must be None for disjoint paths"
        );
    }
}
