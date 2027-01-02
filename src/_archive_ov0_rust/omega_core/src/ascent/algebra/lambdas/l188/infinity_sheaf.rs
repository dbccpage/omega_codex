//! # L188 — ∞-Sheaves
//!
//! An ∞-sheaf on an ∞-site (C, τ) is a presheaf F: C^op → Spaces
//! satisfying descent: for every covering sieve S → hom(-, X),
//! the natural map F(X) → holim F(U_•) is an equivalence.
//!
//! ## Tower bridges
//! ```text
//! down → L186 (∞-topoi), L187 (descent)
//! up   → L189 (object classifier classifies ∞-sheaves)
//! ```

use serde::{Deserialize, Serialize};

/// An ∞-sheaf represented by its value on objects.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InfinitySheaf {
    pub name: String,
    /// Values on objects: object → homotopy type (represented by dimension).
    pub stalks: Vec<(usize, usize)>,
    /// Whether the sheaf satisfies hypercompleteness.
    pub hypercomplete: bool,
    /// Truncation level: n-truncated sheaf has π_k = 0 for k > n.
    pub truncation: Option<usize>,
}

/// Sheaf cohomology of an ∞-sheaf.
///
/// H^n(X; F) = π_0 Map(X, K(F, n))
///
/// For an n-truncated sheaf on a site of cohomological dimension d,
/// H^k(X; F) = 0 for k > n + d.
#[derive(Debug, Clone)]
pub struct SheafCohomology {
    pub sheaf_name: String,
    /// Cohomology groups by degree: H^n ≅ Z^{rank}.
    pub groups: Vec<(usize, usize)>,
}

impl InfinitySheaf {
    /// The constant sheaf on a space A.
    pub fn constant(name: &str, homotopy_dim: usize) -> Self {
        Self {
            name: format!("const_{}", name),
            stalks: vec![],
            hypercomplete: true,
            truncation: Some(homotopy_dim),
        }
    }

    /// The representable sheaf h_X = Hom(-, X).
    pub fn representable(object: usize) -> Self {
        Self {
            name: format!("h_{}", object),
            stalks: vec![(object, 0)],
            hypercomplete: true,
            truncation: Some(0),
        }
    }

    /// Postnikov truncation: τ_≤n(F).
    pub fn truncate(&self, n: usize) -> Self {
        Self {
            name: format!("τ_≤{}({})", n, self.name),
            stalks: self.stalks.clone(),
            hypercomplete: self.hypercomplete,
            truncation: Some(n),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_constant_sheaf() {
        let f = InfinitySheaf::constant("S²", 2);
        assert_eq!(f.truncation, Some(2));
    }
}
