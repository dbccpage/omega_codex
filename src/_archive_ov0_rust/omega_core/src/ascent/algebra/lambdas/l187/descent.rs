//! # L187 — Descent
//!
//! Descent theory in ∞-topoi: the Čech nerve of an effective epimorphism
//! computes the colimit. This is the ∞-categorical generalization of
//! gluing sheaves from local data.
//!
//! ## Tower bridges
//! ```text
//! down → L176 (simplicial sets: Čech nerve is a simplicial object)
//! down → L186 (∞-topoi: descent is a defining property)
//! up   → L188 (∞-sheaf condition uses descent)
//! ```

use crate::ascent::lambdas::l176::simplicial_set::{Simplex, SimplicialSet};

/// The Čech nerve of a morphism f: U → X.
///
/// Č(f)_n = U ×_X U ×_X ... ×_X U  (n+1 copies)
///
/// This is a simplicial object in the ambient ∞-category.
/// For a set-level morphism, vertices of the n-th level are
/// (n+1)-tuples of elements in the fiber.
#[derive(Debug, Clone)]
pub struct CechNerve {
    pub name: String,
    /// The simplicial set encoding the nerve.
    pub nerve: SimplicialSet,
    /// Dimension bound for the computation.
    pub max_level: usize,
}

/// Descent datum: data that glues along a cover.
#[derive(Debug, Clone)]
pub struct DescentDatum {
    /// The covering morphism (encoded as a simplicial map).
    pub cover_vertices: Vec<usize>,
    /// Transition functions: for each pair (i,j) in the cover,
    /// a morphism φ_{ij} satisfying the cocycle condition.
    pub transitions: Vec<((usize, usize), f64)>,
}

impl CechNerve {
    /// Compute the Čech nerve of a surjection U → X.
    ///
    /// For a finite cover U = {U_0, ..., U_m} of X,
    /// the n-simplices of the Čech nerve are (n+1)-tuples
    /// (i_0, ..., i_n) such that U_{i_0} ∩ ... ∩ U_{i_n} ≠ ∅.
    pub fn from_cover(cover_size: usize, max_level: usize) -> Self {
        let mut sset = SimplicialSet::new("Č(U)");
        // 0-simplices: cover elements
        for i in 0..cover_size {
            sset.add_simplex(Simplex::new(vec![i]));
        }
        // 1-simplices: pairwise intersections (assume all nonempty)
        for i in 0..cover_size {
            for j in 0..cover_size {
                sset.add_simplex(Simplex::new(vec![i, j]));
            }
        }
        // 2-simplices: triple intersections
        if max_level >= 2 {
            for i in 0..cover_size {
                for j in 0..cover_size {
                    for k in 0..cover_size {
                        sset.add_simplex(Simplex::new(vec![i, j, k]));
                    }
                }
            }
        }
        Self {
            name: "Čech".to_string(),
            nerve: sset,
            max_level,
        }
    }

    /// Check the cocycle condition on descent data.
    ///
    /// φ_{ik} = φ_{jk} ∘ φ_{ij} on triple overlaps.
    pub fn check_cocycle(datum: &DescentDatum) -> bool {
        // For numeric transitions: φ_{ik} ≈ φ_{jk} * φ_{ij}
        for &((i, k), phi_ik) in &datum.transitions {
            for &((i2, j), phi_ij) in &datum.transitions {
                if i2 != i {
                    continue;
                }
                for &((j2, k2), phi_jk) in &datum.transitions {
                    if j2 != j || k2 != k {
                        continue;
                    }
                    if (phi_ik - phi_jk * phi_ij).abs() > 1e-10 {
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_cech_nerve_construction() {
        let cn = CechNerve::from_cover(3, 2);
        assert_eq!(cn.nerve.simplices_of_dim(0).len(), 3);
    }
}
