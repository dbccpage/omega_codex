//! # L349 — Galois Covering Search
//!
//! **Operator:** `covering space → Galois data (deck group + regularity)`
//!
//! Given a covering space p: E → B, determines:
//! 1. The **deck transformation group** Aut(E/B): homeomorphisms
//!    φ: E → E with p ∘ φ = p.
//! 2. Whether the covering is **Galois (regular)**: Aut(E/B) acts
//!    transitively on each fiber p⁻¹(b).
//!
//! ```text
//! Aut(E/B) = { φ: E → E | p ∘ φ = p }
//! Galois ⟺ |Aut(E/B)| = |p⁻¹(b)| = [π₁(B) : p*π₁(E)]
//! ```
//!
//! For Map-of-Maps: covering spaces reveal hidden symmetries. If the
//! map-space has a Galois covering, operators related by deck
//! transformations are "equivalent up to symmetry" and can be compressed.
//!
//! ## Tower bridges
//! ```text
//! down → L037 (Galois Theory — algebraic Galois = topological Galois)
//!        L023 (Algebraic Topology — fundamental group, covering spaces)
//! up   → L350 (Atlas Coherence — Galois covering = trivializable atlas)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

// ============================================================================
// Types
// ============================================================================

/// A covering space represented discretely: total space vertices mapped
/// to base space vertices by the projection p.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct CoveringSpace {
    /// Total space vertices.
    pub total_vertices: Vec<usize>,
    /// Adjacency in total space: (u, v) undirected.
    pub total_edges: Vec<(usize, usize)>,
    /// Projection: total_vertex → base_vertex.
    pub projection: HashMap<usize, usize>,
    /// Base space vertices.
    pub base_vertices: Vec<usize>,
}

/// A deck transformation: a permutation of total-space vertices
/// preserving the projection.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct DeckTransformation {
    /// The permutation: total_vertex → total_vertex.
    pub mapping: Vec<(usize, usize)>,
}

/// Result of Galois covering analysis.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct GaloisData {
    /// Deck transformation group Aut(E/B).
    pub deck_group: Vec<DeckTransformation>,
    /// Order of the deck group.
    pub group_order: usize,
    /// Degree of the covering (size of a generic fiber).
    pub covering_degree: usize,
    /// Whether the covering is Galois/regular.
    pub is_galois: bool,
    /// Fiber sizes for each base point (should be constant for regular covering).
    pub fiber_sizes: HashMap<usize, usize>,
}

// ============================================================================
// Operator
// ============================================================================

/// Analyze a covering space for Galois structure.
///
/// This is the core SEARCH operator:
/// ```text
/// galois_search: CoveringSpace → GaloisData
/// ```
///
/// Finds all deck transformations by searching for projection-preserving
/// automorphisms of the total space.
pub fn galois_search(covering: &CoveringSpace) -> GaloisData {
    // Build fiber map: base_vertex → set of total_vertices over it
    let mut fibers: HashMap<usize, Vec<usize>> = HashMap::new();
    for (&total_v, &base_v) in &covering.projection {
        fibers.entry(base_v).or_default().push(total_v);
    }
    for fiber in fibers.values_mut() {
        fiber.sort_unstable();
    }

    let fiber_sizes: HashMap<usize, usize> = fibers.iter()
        .map(|(&b, f)| (b, f.len()))
        .collect();

    let covering_degree = fiber_sizes.values().max().copied().unwrap_or(0);

    // Build adjacency in total space
    let adj: HashMap<usize, HashSet<usize>> = {
        let mut adj: HashMap<usize, HashSet<usize>> = HashMap::new();
        for &v in &covering.total_vertices {
            adj.entry(v).or_default();
        }
        for &(u, v) in &covering.total_edges {
            adj.entry(u).or_default().insert(v);
            adj.entry(v).or_default().insert(u);
        }
        adj
    };

    let mut deck_group: Vec<DeckTransformation> = Vec::new();

    // Identity is always a deck transformation
    let mut identity_map: Vec<(usize, usize)> = covering.total_vertices.iter()
        .map(|&v| (v, v))
        .collect();
    identity_map.sort_by_key(|k| k.0);
    deck_group.push(DeckTransformation { mapping: identity_map });

    // Pick a base point with the largest fiber
    if let Some((&_base_pt, fiber)) = fibers.iter().max_by_key(|(_, f)| f.len()) {
        if let Some(&v0) = fiber.first() {
            // Try each fiber point as the image of v0
            for &w0 in fiber.iter().skip(1) {
                if let Some(transform) = try_extend_deck_transform(
                    v0, w0, &covering.projection, &adj, &fibers, &covering.total_vertices
                ) {
                    // Verify it's not already in the group
                    if !deck_group.contains(&transform) {
                        deck_group.push(transform);
                    }
                }
            }
        }
    }

    let group_order = deck_group.len();
    let is_galois = group_order == covering_degree && covering_degree > 0;

    GaloisData {
        deck_group,
        group_order,
        covering_degree,
        is_galois,
        fiber_sizes,
    }
}

/// Try to extend a partial deck transformation (v₀ ↦ w₀) to a full one.
fn try_extend_deck_transform(
    v0: usize,
    w0: usize,
    projection: &HashMap<usize, usize>,
    adj: &HashMap<usize, HashSet<usize>>,
    fibers: &HashMap<usize, Vec<usize>>,
    all_vertices: &[usize]
) -> Option<DeckTransformation> {
    let mut mapping: HashMap<usize, usize> = HashMap::new();
    let mut queue: std::collections::VecDeque<(usize, usize)> = std::collections::VecDeque::new();

    mapping.insert(v0, w0);
    queue.push_back((v0, w0));

    while let Some((v, w)) = queue.pop_front() {
        // For each neighbor of v in the total space
        let v_neighbors = match adj.get(&v) {
            Some(ns) => ns,
            None => continue,
        };
        let w_neighbors = match adj.get(&w) {
            Some(ns) => ns,
            None => return None, // w should have neighbors too
        };

        for &vn in v_neighbors {
            if mapping.contains_key(&vn) { continue; }

            // vn maps to some wn where:
            // 1. p(wn) = p(vn) (same fiber)
            // 2. wn is adjacent to w
            let vn_base = match projection.get(&vn) {
                Some(b) => b,
                None => return None,
            };
            let vn_fiber = match fibers.get(vn_base) {
                Some(f) => f,
                None => return None,
            };

            let wn = vn_fiber.iter()
                .find(|&&candidate| {
                    w_neighbors.contains(&candidate) && !mapping.values().any(|&m| m == candidate)
                });

            match wn {
                Some(&wn) => {
                    mapping.insert(vn, wn);
                    queue.push_back((vn, wn));
                }
                None => return None, // Cannot extend
            }
        }
    }

    // Must be a total bijection
    if mapping.len() != all_vertices.len() {
        return None;
    }

    let mut transform: Vec<(usize, usize)> = mapping.into_iter().collect();
    transform.sort_by_key(|&(k, _)| k);
    Some(DeckTransformation { mapping: transform })
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_trivial_covering() {
        // Identity covering: E = B
        let covering = CoveringSpace {
            total_vertices: vec![0, 1, 2],
            total_edges: vec![(0, 1), (1, 2)],
            projection: [(0, 0), (1, 1), (2, 2)].into_iter().collect(),
            base_vertices: vec![0, 1, 2],
        };
        let data = galois_search(&covering);
        assert_eq!(data.covering_degree, 1);
        assert!(data.is_galois); // Trivial covering is always Galois
    }

    #[test]
    fn test_double_covering_circle() {
        // Double covering of a 3-cycle: 6 vertices, each base vertex has 2 lifts
        // Base: 0 - 1 - 2 - 0 (triangle)
        // Total: 0a-1a-2a-0a and 0b-1b-2b-0b with cross edges
        // To make it connected, we do: 0a-1a-2a-0b-1b-2b-0a (a 6-cycle)
        // p(0a)=p(0b)=10, p(1a)=p(1b)=11, p(2a)=p(2b)=12
        let covering = CoveringSpace {
            total_vertices: vec![0, 1, 2, 3, 4, 5],
            total_edges: vec![
                (0, 1), (1, 2), (2, 3), // 0a-1a-2a-0b
                (3, 4), (4, 5), (5, 0), // 0b-1b-2b-0a
            ],
            projection: [
                (0, 10), (3, 10),
                (1, 11), (4, 11),
                (2, 12), (5, 12),
            ].into_iter().collect(),
            base_vertices: vec![10, 11, 12],
        };
        let data = galois_search(&covering);
        assert_eq!(data.covering_degree, 2);
        assert!(data.is_galois);
        assert_eq!(data.group_order, 2);
    }
}
