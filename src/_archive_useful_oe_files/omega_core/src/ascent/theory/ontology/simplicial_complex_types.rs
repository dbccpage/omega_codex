//! # Simplicial Complex Types — Ontology Layer
//!
//! This module consolidates simplicial complex representations used across the
//! Ascent Tower. Each variant represents a different vertex labeling scheme.
//!
//! ## Variant Summary
//!
//! | Type | Vertex Type | Cell Names | Use Case |
//! |------|-------------|------------|----------|
//! | `SimplicialComplex` | `usize` | faces | Algebraic topology, Betti numbers |
//! | `NamedSimplicialComplex` | `String` | triangles | Type-safe chain complexes |
//!
//! ## Source Lambdas
//!
//! - `SimplicialComplex`: Originally in `l023_3/algtopo.rs`
//! - `NamedSimplicialComplex`: Originally `SimplicialComplex` in `l028/chain_complex_typed.rs`

use std::collections::HashSet;

// ============================================================================
// 1. SimplicialComplex — Numeric Vertices (Algebraic Topology)
// ============================================================================

/// Simplicial complex with numeric vertex labels.
///
/// Standard representation for algebraic topology computations:
/// Betti numbers, Euler characteristic, homology groups.
///
/// Originally in `l023_3/algtopo.rs`.
#[derive(Debug, Clone)]
pub struct SimplicialComplex {
    /// 0-simplices (vertices) as numeric indices.
    pub vertices: Vec<usize>,
    /// 1-simplices (edges) as pairs of vertex indices.
    pub edges: Vec<(usize, usize)>,
    /// 2-simplices (faces/triangles) as triples of vertex indices.
    pub faces: Vec<(usize, usize, usize)>,
}

impl SimplicialComplex {
    /// Euler characteristic: V - E + F.
    pub fn euler_char(&self) -> i64 {
        self.vertices.len() as i64 - self.edges.len() as i64 + self.faces.len() as i64
    }

    /// Betti number beta_0 = number of connected components.
    pub fn beta0(&self) -> usize {
        if self.vertices.is_empty() {
            return 0;
        }
        // Union-find
        let n = *self.vertices.iter().max().unwrap() + 1;
        let mut parent: Vec<usize> = (0..n).collect();
        fn find(p: &mut [usize], x: usize) -> usize {
            if p[x] != x {
                p[x] = find(p, p[x]);
            }
            p[x]
        }
        for &(u, v) in &self.edges {
            let pu = find(&mut parent, u);
            let pv = find(&mut parent, v);
            if pu != pv {
                parent[pu] = pv;
            }
        }
        let mut roots: HashSet<usize> = HashSet::new();
        for &v in &self.vertices {
            roots.insert(find(&mut parent, v));
        }
        roots.len()
    }

    /// beta_1 = E - V + beta_0 (from Euler: chi = beta_0 - beta_1 + beta_2 for surfaces).
    pub fn beta1_estimate(&self) -> i64 {
        self.edges.len() as i64 - self.vertices.len() as i64 + self.beta0() as i64
    }
}

// ============================================================================
// 2. NamedSimplicialComplex — String Vertices (Type-Safe Chain Complexes)
// ============================================================================

/// Simplicial complex with named (String) vertex labels.
///
/// Used for type-safe chain complex construction where vertices
/// have semantic meaning (e.g., "A", "B", "C" for a triangle).
///
/// Originally `SimplicialComplex` in `l028/chain_complex_typed.rs`.
#[derive(Debug, Clone)]
pub struct NamedSimplicialComplex {
    /// 0-simplices (vertices) as named strings.
    pub vertices: Vec<String>,
    /// 1-simplices (edges) as pairs of vertex indices (v0 < v1).
    pub edges: Vec<(usize, usize)>,
    /// 2-simplices (triangles) as triples of vertex indices (v0 < v1 < v2).
    pub triangles: Vec<(usize, usize, usize)>,
}

impl NamedSimplicialComplex {
    /// Find the index of an edge (v0, v1) with v0 < v1.
    pub fn find_edge(&self, v0: usize, v1: usize) -> Option<usize> {
        let (a, b) = if v0 < v1 { (v0, v1) } else { (v1, v0) };
        self.edges.iter().position(|&(x, y)| x == a && y == b)
    }

    /// Euler characteristic: V - E + T.
    pub fn euler_char(&self) -> i64 {
        self.vertices.len() as i64 - self.edges.len() as i64 + self.triangles.len() as i64
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_simplicial_complex_euler() {
        // Filled triangle: V=3, E=3, F=1 -> chi=1
        let c = SimplicialComplex {
            vertices: vec![0, 1, 2],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            faces: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
    }

    #[test]
    fn test_simplicial_complex_beta0() {
        // Two disconnected vertices
        let c = SimplicialComplex {
            vertices: vec![0, 1],
            edges: vec![],
            faces: vec![],
        };
        assert_eq!(c.beta0(), 2);
    }

    #[test]
    fn test_named_simplicial_complex() {
        let c = NamedSimplicialComplex {
            vertices: vec!["A".to_string(), "B".to_string(), "C".to_string()],
            edges: vec![(0, 1), (1, 2), (0, 2)],
            triangles: vec![(0, 1, 2)],
        };
        assert_eq!(c.euler_char(), 1);
        assert_eq!(c.find_edge(0, 1), Some(0));
        assert_eq!(c.find_edge(1, 0), Some(0)); // Order-independent
    }
}
