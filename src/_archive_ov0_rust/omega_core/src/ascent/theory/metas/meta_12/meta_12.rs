//! --- yaml
//! title: Meta 12
//! file_name: meta_12.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-12: Cohomological (Ariadne) — H¹ Obstruction Detector
//!
//! Category: Chain complexes over GF(2). The boundary operator δ maps
//! 0-cochains (vertex signs) to 1-cochains (edge defects). H¹ = ker(δ₁)/im(δ₀)
//! measures the topological obstructions that cannot be gauged away.
//!
//! FSP question: "Is there an obstruction in H¹?"
//!
//! Free functor (UP): Lift an FspProblem to a CochainComplex with GF(2) coefficients.
//! Forgetful functor (DOWN): Project the complex back to (h1_dimension, classification).
//! Monad T = R∘L: The "cohomological audit" monad — compute, cache, and thread H¹ data.

use super::dgla_audit::H1CohomologyDiagnostic;
use crate::ascent::{AscentLevel, FspClassification, FspProblem, FspView};

// ============================================================================
// Object: CochainComplex over GF(2)
// ============================================================================

/// A cochain complex C⁰ →δ₀ C¹ →δ₁ C² over GF(2).
///
/// - C⁰ = vertex signs (0-cochains): Vec<u8> with values in {0,1}
/// - C¹ = edge defects (1-cochains): computed as δ₀(σ)_e = σ(v) ⊕ σ(w)
/// - dim H¹ = dim(ker δ₁) - dim(im δ₀) = β₁ (first Betti number)
#[derive(Debug, Clone)]
pub struct CochainComplex {
    /// Number of vertices (dimension of C⁰).
    pub n_vertices: usize,
    /// Adjacency list: edges as (u, v) pairs, 0-indexed.
    pub edges: Vec<(usize, usize)>,
    /// Vertex sign assignment (0 or 1 in GF(2)).
    pub vertex_signs: Vec<u8>,
}

impl CochainComplex {
    /// Compute the coboundary δ₀: C⁰ → C¹.
    /// For each edge (u,v), the edge cochain value is σ(u) ⊕ σ(v).
    pub fn coboundary_0(&self) -> Vec<u8> {
        self.edges
            .iter()
            .map(|&(u, v)| self.vertex_signs[u] ^ self.vertex_signs[v])
            .collect()
    }

    /// Count the number of frustrated edges (δ₀ = 1).
    pub fn n_frustrated_edges(&self) -> usize {
        self.coboundary_0().iter().filter(|&&x| x == 1).count()
    }

    /// Compute dim H¹ over GF(2) using Euler characteristic.
    ///
    /// For a connected graph: β₁ = |E| - |V| + 1
    /// For a disconnected graph: β₁ = |E| - |V| + #components
    ///
    /// This gives the number of independent cycles — each cycle is a
    /// potential H¹ obstruction carrier.
    pub fn h1_dimension(&self) -> usize {
        let n_components = self.count_components();
        let e = self.edges.len();
        let v = self.n_vertices;
        if e + n_components > v {
            e - v + n_components
        } else {
            0
        }
    }

    /// Count connected components via union-find.
    fn count_components(&self) -> usize {
        let mut parent: Vec<usize> = (0..self.n_vertices).collect();

        fn find(parent: &mut Vec<usize>, x: usize) -> usize {
            if parent[x] != x {
                parent[x] = find(parent, parent[x]);
            }
            parent[x]
        }

        {
            let mut __iter = (&self.edges).into_iter();
            loop {
                match __iter.next() {
                    Some(&(u, v)) => {
                        let pu = find(&mut parent, u);
                        let pv = find(&mut parent, v);
                        if pu != pv {
                            parent[pu] = pv;
                        }
                    }
                    None => break,
                }
            }
        }

        let mut roots = std::collections::HashSet::new();
        {
            let mut __iter = (0..self.n_vertices).into_iter();
            loop {
                match __iter.next() {
                    Some(i) => {
                        roots.insert(find(&mut parent, i));
                    }
                    None => break,
                }
            }
        }
        roots.len()
    }

    /// Compute the ℓ¹ coboundary norm: ‖δ₀σ‖₁ = Σ_e |σ(u) ⊕ σ(v)|
    pub fn l1_coboundary_norm(&self) -> f64 {
        self.n_frustrated_edges() as f64
    }

    /// Classify the complex into an H¹ diagnostic.
    pub fn diagnose(&self) -> H1CohomologyDiagnostic {
        let h1_dim = self.h1_dimension();
        let n_frustrated = self.n_frustrated_edges();
        let n_edges = self.edges.len();

        // Stabilizer entropy: fraction of total sign freedom that is gauge-removable.
        // With n vertices, we have n sign degrees of freedom.
        // dim(im δ₀) = n_vertices - n_components (rank of the coboundary).
        let n_components = self.count_components();
        let rank_delta_0 = if self.n_vertices > n_components {
            self.n_vertices - n_components
        } else {
            0
        };
        let stabilizer_entropy = if self.n_vertices > 0 {
            rank_delta_0 as f64 / self.n_vertices as f64
        } else {
            0.0
        };

        let classification = if n_frustrated == 0 {
            "Stoquastic".to_string()
        } else if h1_dim == 0 {
            "GaugeRemovable".to_string()
        } else {
            "TopologicallyIrreducible".to_string()
        };

        let is_stoquastic = n_frustrated == 0;

        H1CohomologyDiagnostic {
            h1_dimension: h1_dim,
            is_stoquastic,
            n_sign_cycles: h1_dim,
            stabilizer_entropy,
            classification,
            spectral_gap: None,
            fast_path_spectral_descent: false,
        }
    }
}

// ============================================================================
// Free / Forgetful Functors
// ============================================================================

/// Free functor: Lift an FspProblem into a CochainComplex.
///
/// Constructs a complete graph K_n with all-zero vertex signs (trivial cocycle).
/// The caller should then assign signs via problem-specific logic.
pub fn free_cochain(problem: &FspProblem) -> CochainComplex {
    let n = problem.n_sites;
    let mut edges = Vec::new();
    {
        let mut __iter = (0..n).into_iter();
        loop {
            match __iter.next() {
                Some(i) => {
                    let mut __iter = ((i + 1)..n).into_iter();
                    loop {
                        match __iter.next() {
                            Some(j) => {
                                edges.push((i, j));
                            }
                            None => break,
                        }
                    }
                }
                None => break,
            }
        }
    }
    CochainComplex {
        n_vertices: n,
        edges,
        vertex_signs: vec![0; n],
    }
}

/// Forgetful functor: Project a CochainComplex back to its FspClassification.
pub fn forget_to_classification(complex: &CochainComplex) -> FspClassification {
    let diag = complex.diagnose();
    if diag.is_stoquastic {
        FspClassification::Stoquastic
    } else if diag.h1_dimension == 0 {
        FspClassification::GaugeRemovable
    } else {
        FspClassification::TopologicallyIrreducible
    }
}

// ============================================================================
// AscentLevel Implementation
// ============================================================================

/// Meta-12: Cohomological — the Ariadne (thread through the labyrinth).
pub struct Meta12;

impl AscentLevel for Meta12 {
    type Object = CochainComplex;

    fn character() -> &'static str {
        "Ariadne"
    }

    fn level() -> u8 {
        12
    }
}

impl Meta12 {
    /// Lift from Meta-11 (affine resource) to Meta-12 (cochain complex).
    pub fn lift(problem: &FspProblem) -> CochainComplex {
        free_cochain(problem)
    }

    /// Project back: extract classification.
    pub fn forget(complex: &CochainComplex) -> FspClassification {
        forget_to_classification(complex)
    }

    /// FSP reduction at this level: H¹ obstruction report.
    pub fn fsp_reduction(complex: &CochainComplex) -> FspView {
        let diag = complex.diagnose();
        FspView {
            level: 12,
            character: "Ariadne",
            description: format!(
                "H¹ dim={}, frustrated edges={}, classification={}",
                diag.h1_dimension, diag.n_sign_cycles, diag.classification,
            ),
            classification: Some(forget_to_classification(complex)),
            problem: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_triangle_no_frustration() {
        let complex = CochainComplex {
            n_vertices: 3,
            edges: vec![(0, 1), (1, 2), (0, 2)],
            vertex_signs: vec![0, 0, 0], // all same sign
        };
        assert_eq!(complex.n_frustrated_edges(), 0);
        assert_eq!(complex.h1_dimension(), 1); // triangle has β₁ = 1
        assert!(complex.diagnose().is_stoquastic);
    }

    #[test]
    fn test_triangle_frustrated() {
        // Assign signs 0, 1, 0 → edges (0,1)=1, (1,2)=1, (0,2)=0
        let complex = CochainComplex {
            n_vertices: 3,
            edges: vec![(0, 1), (1, 2), (0, 2)],
            vertex_signs: vec![0, 1, 0],
        };
        assert_eq!(complex.n_frustrated_edges(), 2);
        assert_eq!(complex.l1_coboundary_norm(), 2.0);
    }

    #[test]
    fn test_tree_h1_zero() {
        // A tree (path graph) with 4 vertices: 0-1-2-3
        let complex = CochainComplex {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3)],
            vertex_signs: vec![0, 1, 0, 1],
        };
        assert_eq!(complex.h1_dimension(), 0); // trees have β₁ = 0
    }

    #[test]
    fn test_square_with_cycle() {
        // Square: 0-1, 1-2, 2-3, 3-0
        let complex = CochainComplex {
            n_vertices: 4,
            edges: vec![(0, 1), (1, 2), (2, 3), (0, 3)],
            vertex_signs: vec![0, 0, 0, 0],
        };
        assert_eq!(complex.h1_dimension(), 1); // one independent cycle
        assert_eq!(complex.n_frustrated_edges(), 0);
    }

    #[test]
    fn test_disconnected_graph() {
        // Two disconnected edges: (0,1) and (2,3)
        let complex = CochainComplex {
            n_vertices: 4,
            edges: vec![(0, 1), (2, 3)],
            vertex_signs: vec![0, 1, 0, 0],
        };
        assert_eq!(complex.h1_dimension(), 0); // two trees
        assert_eq!(complex.n_frustrated_edges(), 1);
    }

    #[test]
    fn test_classification_stoquastic() {
        let complex = CochainComplex {
            n_vertices: 3,
            edges: vec![(0, 1), (1, 2), (0, 2)],
            vertex_signs: vec![0, 0, 0],
        };
        let diag = complex.diagnose();
        assert_eq!(diag.classification, "Stoquastic");
    }

    #[test]
    fn test_free_cochain_complete_graph() {
        let problem = FspProblem {
            n_sites: 4,
            classification: FspClassification::Stoquastic,
        };
        let complex = free_cochain(&problem);
        assert_eq!(complex.n_vertices, 4);
        assert_eq!(complex.edges.len(), 6); // C(4,2) = 6
        assert_eq!(complex.vertex_signs, vec![0, 0, 0, 0]);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta12::character(), "Ariadne");
        assert_eq!(Meta12::level(), 12);
    }
}
