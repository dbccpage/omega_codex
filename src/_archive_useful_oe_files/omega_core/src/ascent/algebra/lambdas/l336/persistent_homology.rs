//! # L336 — Persistent Homology
//!
//! **Operator:** `filtration → barcode`
//!
//! Given a filtered simplicial complex K₀ ⊂ K₁ ⊂ … ⊂ Kₙ, compute the
//! persistence barcode: the multiset of intervals [bᵢ, dᵢ) recording when
//! each homological feature (connected component, loop, void, …) is born
//! and when it dies.
//!
//! The core algorithm is the **persistence algorithm** (Edelsbrunner–Letscher–
//! Zomorodian, 2002): reduce the boundary matrix via column operations to
//! read off the pairing.
//!
//! ```text
//! ∂: Cₚ(K) → Cₚ₋₁(K)       boundary operator
//! R = reduce(∂)              column reduction (low-star algorithm)
//! barcode = { [birth(j), death(j)) : low(R_j) defined }
//! ```
//!
//! ## Tower bridges
//! ```text
//! down → L023 (Algebraic Topology — homology groups)
//!        L337 (Vietoris-Rips — provides filtration input)
//!        L338 (Čech Complex — alternative filtration)
//! up   → L341 (Persistence Diagram — consumes barcodes)
//!        L349 (Atlas Coherence — uses persistence for obstruction detection)
//! ```

use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

// ============================================================================
// Types
// ============================================================================

/// A simplex in the filtered complex, tagged with its filtration value.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct FilteredSimplex {
    /// Vertex indices forming this simplex (sorted).
    pub vertices: Vec<usize>,
    /// Filtration value at which this simplex enters.
    pub filtration_value: f64,
}

impl FilteredSimplex {
    /// The dimension of this simplex (0 = vertex, 1 = edge, …).
    pub fn dimension(&self) -> usize {
        if self.vertices.is_empty() {
            0
        } else {
            self.vertices.len() - 1
        }
    }

    /// Compute the boundary as a set of (dim-1)-faces.
    pub fn boundary_faces(&self) -> Vec<Vec<usize>> {
        if self.vertices.len() <= 1 {
            return vec![];
        }
        (0..self.vertices.len())
            .map(|i| {
                let mut face = self.vertices.clone();
                face.remove(i);
                face
            })
            .collect()
    }
}

/// A filtered simplicial complex: simplices ordered by filtration value.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Filtration {
    /// Simplices sorted by (filtration_value, dimension, lexicographic).
    pub simplices: Vec<FilteredSimplex>,
}

/// A persistence interval [birth, death). If death is None, the feature persists.
#[derive(Debug, Clone, PartialEq, Serialize, Deserialize)]
pub struct PersistenceInterval {
    /// Homological dimension of the feature.
    pub dimension: usize,
    /// Filtration value at birth.
    pub birth: f64,
    /// Filtration value at death (None = essential, lives forever).
    pub death: Option<f64>,
}

impl PersistenceInterval {
    /// The persistence (lifetime) of this feature.
    pub fn persistence(&self) -> f64 {
        match self.death {
            Some(d) => d - self.birth,
            None => f64::INFINITY,
        }
    }
}

/// A persistence barcode: the complete topological summary of a filtration.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct Barcode {
    pub intervals: Vec<PersistenceInterval>,
}

// ============================================================================
// Operator
// ============================================================================

/// Compute the persistence barcode of a filtered simplicial complex.
///
/// This is the core SEARCH operator:
/// ```text
/// persistent_homology: Filtration → Barcode
/// ```
///
/// Uses the standard persistence algorithm (column reduction on the
/// boundary matrix over ℤ/2ℤ).
pub fn compute_persistence(filtration: &Filtration) -> Barcode {
    let n = filtration.simplices.len();
    if n == 0 {
        return Barcode { intervals: vec![] };
    }

    // Build index map: vertex-set → column index
    let simplex_index: BTreeMap<Vec<usize>, usize> = filtration
        .simplices
        .iter()
        .enumerate()
        .map(|(i, s)| (s.vertices.clone(), i))
        .collect();

    // Boundary matrix columns (sparse, over ℤ/2ℤ = sets of row indices)
    let mut columns: Vec<Vec<usize>> = Vec::with_capacity(n);
    for simplex in &filtration.simplices {
        let faces = simplex.boundary_faces();
        let mut col: Vec<usize> = faces
            .iter()
            .filter_map(|face| simplex_index.get(face).copied())
            .collect();
        col.sort_unstable();
        columns.push(col);
    }

    // low(col) = max index in column, or None if empty
    let low = |col: &[usize]| -> Option<usize> { col.last().copied() };

    // Column reduction (standard persistence algorithm)
    let mut low_to_col: BTreeMap<usize, usize> = BTreeMap::new();
    for j in 0..n {
        loop {
            match low(&columns[j]) {
                None => break,
                Some(l) => {
                    if let Some(&k) = low_to_col.get(&l) {
                        // XOR (symmetric difference) columns[j] ^= columns[k]
                        let col_k = columns[k].clone();
                        sym_diff(&mut columns[j], &col_k);
                    } else {
                        low_to_col.insert(l, j);
                        break;
                    }
                }
            }
        }
    }

    // Read off the barcode
    let mut intervals = Vec::new();
    let mut paired: Vec<bool> = vec![false; n];

    for (&birth_idx, &death_idx) in &low_to_col {
        paired[birth_idx] = true;
        paired[death_idx] = true;
        let dim = filtration.simplices[birth_idx].dimension();
        let b = filtration.simplices[birth_idx].filtration_value;
        let d = filtration.simplices[death_idx].filtration_value;
        if (d - b).abs() > 1e-15 {
            intervals.push(PersistenceInterval {
                dimension: dim,
                birth: b,
                death: Some(d),
            });
        }
    }

    // Essential features: unpaired simplices
    for i in 0..n {
        if !paired[i] && columns[i].is_empty() {
            // This is a cycle that never dies
            let dim = filtration.simplices[i].dimension();
            intervals.push(PersistenceInterval {
                dimension: dim,
                birth: filtration.simplices[i].filtration_value,
                death: None,
            });
        }
    }

    intervals.sort_by(|a, b| {
        a.dimension.cmp(&b.dimension).then(
            a.birth
                .partial_cmp(&b.birth)
                .unwrap_or(std::cmp::Ordering::Equal),
        )
    });

    Barcode { intervals }
}

/// Symmetric difference of two sorted vectors (ℤ/2ℤ addition).
fn sym_diff(a: &mut Vec<usize>, b: &[usize]) {
    let old_a = std::mem::take(a);
    let mut ia = 0;
    let mut ib = 0;
    while ia < old_a.len() && ib < b.len() {
        match old_a[ia].cmp(&b[ib]) {
            std::cmp::Ordering::Less => {
                a.push(old_a[ia]);
                ia += 1;
            }
            std::cmp::Ordering::Greater => {
                a.push(b[ib]);
                ib += 1;
            }
            std::cmp::Ordering::Equal => {
                ia += 1;
                ib += 1;
            } // cancel mod 2
        }
    }
    a.extend_from_slice(&old_a[ia..]);
    a.extend_from_slice(&b[ib..]);
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    /// Build a triangle (3 vertices, 3 edges, 1 face) with staggered filtration.
    fn triangle_filtration() -> Filtration {
        Filtration {
            simplices: vec![
                FilteredSimplex {
                    vertices: vec![0],
                    filtration_value: 0.0,
                },
                FilteredSimplex {
                    vertices: vec![1],
                    filtration_value: 0.0,
                },
                FilteredSimplex {
                    vertices: vec![2],
                    filtration_value: 0.0,
                },
                FilteredSimplex {
                    vertices: vec![0, 1],
                    filtration_value: 1.0,
                },
                FilteredSimplex {
                    vertices: vec![0, 2],
                    filtration_value: 2.0,
                },
                FilteredSimplex {
                    vertices: vec![1, 2],
                    filtration_value: 3.0,
                },
                FilteredSimplex {
                    vertices: vec![0, 1, 2],
                    filtration_value: 4.0,
                },
            ],
        }
    }

    #[test]
    fn test_persistence_on_triangle() {
        let f = triangle_filtration();
        let barcode = compute_persistence(&f);
        // Should have H0 features (connected components merging)
        // and an H1 feature (loop born at t=3 when triangle closes, dies at t=4)
        let h0: Vec<_> = barcode
            .intervals
            .iter()
            .filter(|i| i.dimension == 0)
            .collect();
        let h1: Vec<_> = barcode
            .intervals
            .iter()
            .filter(|i| i.dimension == 1)
            .collect();

        // 3 vertices born at 0; two die when edges connect them, one is essential
        assert!(!h0.is_empty());
        // One loop born at t=3, killed by the 2-simplex at t=4
        assert_eq!(h1.len(), 1);
        assert_eq!(h1[0].birth, 3.0);
        assert_eq!(h1[0].death, Some(4.0));
    }

    #[test]
    fn test_empty_filtration() {
        let f = Filtration { simplices: vec![] };
        let barcode = compute_persistence(&f);
        assert!(barcode.intervals.is_empty());
    }

    #[test]
    fn test_persistence_interval_lifetime() {
        let finite = PersistenceInterval {
            dimension: 0,
            birth: 1.0,
            death: Some(5.0),
        };
        assert!((finite.persistence() - 4.0).abs() < 1e-10);

        let essential = PersistenceInterval {
            dimension: 0,
            birth: 0.0,
            death: None,
        };
        assert!(essential.persistence().is_infinite());
    }

    #[test]
    fn test_simplex_dimension() {
        assert_eq!(
            FilteredSimplex {
                vertices: vec![0],
                filtration_value: 0.0
            }
            .dimension(),
            0
        );
        assert_eq!(
            FilteredSimplex {
                vertices: vec![0, 1],
                filtration_value: 0.0
            }
            .dimension(),
            1
        );
        assert_eq!(
            FilteredSimplex {
                vertices: vec![0, 1, 2],
                filtration_value: 0.0
            }
            .dimension(),
            2
        );
    }
}
