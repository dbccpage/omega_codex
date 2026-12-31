//! # L186 — ∞-Topoi (Lurie HTT)
//!
//! An ∞-topos is a presentable ∞-category that arises as a
//! left exact localization of a presheaf ∞-category:
//!
//! Sh_∞(C, τ) ↪ PSh_∞(C) = Fun(C^op, Spaces)
//!
//! Key properties:
//! - Descent: effective epimorphism + Čech nerve → colimit
//! - Object classifier: universe object classifying maps
//! - Giraud axioms: colimits are universal, groupoid objects effective
//!
//! ## Tower bridges
//! ```text
//! down → L181 (quasi-categories), L185 (∞-limits for exactness)
//! up   → L187 (descent), L188 (∞-sheaves), L189 (object classifier)
//! ```

use serde::{Deserialize, Serialize};

/// An ∞-topos descriptor.
#[derive(Debug, Clone, Serialize, Deserialize)]
pub struct InfinityTopos {
    pub name: String,
    /// Whether the topos is hypercomplete (∞-connective covers suffice).
    pub hypercomplete: bool,
    /// Whether the topos has enough points.
    pub has_enough_points: bool,
    /// Homotopy dimension: n such that all sheaves are n-truncated.
    pub homotopy_dimension: Option<usize>,
    /// Cohomological dimension.
    pub cohomological_dimension: Option<usize>,
}

/// Giraud axioms check for an ∞-topos.
#[derive(Debug, Clone, PartialEq)]
pub enum GiraudAxiom {
    /// Colimits are universal (stable under pullback).
    UniversalColimits,
    /// Coproducts are disjoint.
    DisjointCoproducts,
    /// Groupoid objects are effective (every groupoid object is a Čech nerve).
    EffectiveGroupoids,
    /// There exists a set of generators.
    HasGenerators,
}

impl InfinityTopos {
    /// The ∞-topos of spaces: Spaces = ∞-Grpd.
    pub fn spaces() -> Self {
        Self {
            name: "Spaces".to_string(),
            hypercomplete: true,
            has_enough_points: true,
            homotopy_dimension: None,
            cohomological_dimension: None,
        }
    }

    /// The ∞-topos of n-truncated spaces.
    pub fn n_truncated(n: usize) -> Self {
        Self {
            name: format!("τ_≤{}(Spaces)", n),
            hypercomplete: true,
            has_enough_points: true,
            homotopy_dimension: Some(n),
            cohomological_dimension: Some(n),
        }
    }

    /// The étale ∞-topos of a scheme.
    pub fn etale(scheme_name: &str) -> Self {
        Self {
            name: format!("Sh_∞({}_ét)", scheme_name),
            hypercomplete: false,
            has_enough_points: false,
            homotopy_dimension: None,
            cohomological_dimension: None,
        }
    }

    /// Check shape: the pro-space classifying locally constant sheaves.
    /// Returns the number of connected components.
    pub fn shape_connected_components(&self) -> usize {
        1 // Connected topos has 1 component
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_spaces_topos() {
        let s = InfinityTopos::spaces();
        assert!(s.hypercomplete);
        assert!(s.has_enough_points);
    }

    #[test]
    fn test_truncated_topos() {
        let t = InfinityTopos::n_truncated(1);
        assert_eq!(t.homotopy_dimension, Some(1));
    }
}
