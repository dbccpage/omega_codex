//! --- yaml
//! title: Meta 20
//! file_name: meta_20.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-20: Symmetry Break (Giordano) — Phase Transition / Ground State
//!
//! FSP question: "Which symmetry breaks?"
//!
//! Detects spontaneous symmetry breaking by comparing the symmetry group
//! of the Hamiltonian (full_symmetry_dim) with the symmetry group of the
//! ground state (residual_symmetry_dim). The broken generators form the
//! coset space G/H, and the Goldstone count = dim(G) - dim(H).

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

/// Symmetry breaking analysis.
#[derive(Debug, Clone)]
pub struct SymmetryBreakData {
    /// Dimension of the full symmetry group G of the Hamiltonian.
    pub full_symmetry_dim: usize,
    /// Dimension of the residual symmetry group H of the ground state.
    pub residual_symmetry_dim: usize,
    /// Order parameter magnitude (0 = symmetric, >0 = broken).
    pub order_parameter: f64,
    /// Temperature / coupling parameter.
    pub control_parameter: f64,
    /// Critical value of the control parameter.
    pub critical_value: f64,
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum PhaseClassification {
    /// Symmetric phase: order parameter ≈ 0, full symmetry preserved.
    Symmetric,
    /// Broken phase: order parameter > 0, some generators broken.
    Broken { goldstone_count: usize },
    /// Critical point: at or near the phase transition.
    Critical,
    /// Indeterminate.
    Indeterminate,
}

const ORDER_THRESHOLD: f64 = 1e-8;
const CRITICAL_WINDOW: f64 = 0.05; // relative width around critical point

impl SymmetryBreakData {
    /// Number of broken generators (Goldstone modes).
    pub fn goldstone_count(&self) -> usize {
        if self.full_symmetry_dim > self.residual_symmetry_dim {
            self.full_symmetry_dim - self.residual_symmetry_dim
        } else {
            0
        }
    }

    /// Relative distance from the critical point.
    pub fn reduced_parameter(&self) -> f64 {
        if self.critical_value.abs() < 1e-15 {
            return f64::INFINITY;
        }
        (self.control_parameter - self.critical_value) / self.critical_value
    }

    /// Classify the phase.
    pub fn classify(&self) -> PhaseClassification {
        if self.full_symmetry_dim == 0 {
            return PhaseClassification::Indeterminate;
        }

        let near_critical = self.reduced_parameter().abs() < CRITICAL_WINDOW;
        if near_critical {
            return PhaseClassification::Critical;
        }

        if self.order_parameter.abs() < ORDER_THRESHOLD {
            PhaseClassification::Symmetric
        } else {
            PhaseClassification::Broken {
                goldstone_count: self.goldstone_count(),
            }
        }
    }

    /// Project to OmegaVerdict.
    ///
    /// Symmetric → Diamond (no obstruction).
    /// Broken → SovereignParadox (structured symmetry breaking).
    /// Critical → Goo (at the phase boundary, needs RG).
    /// Indeterminate → Void.
    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.classify() {
            PhaseClassification::Symmetric => OmegaVerdict::Diamond,
            PhaseClassification::Broken { .. } => OmegaVerdict::SovereignParadox,
            PhaseClassification::Critical => OmegaVerdict::Goo,
            PhaseClassification::Indeterminate => OmegaVerdict::Void,
        }
    }
}

pub struct Meta20;

impl AscentLevel for Meta20 {
    type Object = SymmetryBreakData;
    fn character() -> &'static str {
        "Giordano"
    }
    fn level() -> u8 {
        20
    }
}

impl Meta20 {
    pub fn lift(
        full: usize,
        residual: usize,
        order: f64,
        ctrl: f64,
        crit: f64,
    ) -> SymmetryBreakData {
        SymmetryBreakData {
            full_symmetry_dim: full,
            residual_symmetry_dim: residual,
            order_parameter: order,
            control_parameter: ctrl,
            critical_value: crit,
        }
    }
    pub fn forget(d: &SymmetryBreakData) -> PhaseClassification {
        d.classify()
    }
    pub fn fsp_reduction(d: &SymmetryBreakData) -> FspView {
        FspView {
            level: 20,
            character: "Giordano",
            description: format!(
                "G_dim={}, H_dim={}, goldstone={}, order={:.4}, {:?}",
                d.full_symmetry_dim,
                d.residual_symmetry_dim,
                d.goldstone_count(),
                d.order_parameter,
                d.classify()
            ),
            classification: None,
            problem: None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symmetric_phase() {
        let d = SymmetryBreakData {
            full_symmetry_dim: 3,
            residual_symmetry_dim: 3,
            order_parameter: 0.0,
            control_parameter: 2.0,
            critical_value: 1.0,
        };
        assert!(matches!(d.classify(), PhaseClassification::Symmetric));
        assert_eq!(d.goldstone_count(), 0);
        assert_eq!(d.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_broken_phase() {
        let d = SymmetryBreakData {
            full_symmetry_dim: 3,
            residual_symmetry_dim: 1,
            order_parameter: 0.8,
            control_parameter: 0.5,
            critical_value: 1.0,
        };
        assert!(matches!(
            d.classify(),
            PhaseClassification::Broken { goldstone_count: 2 }
        ));
        assert_eq!(d.to_verdict(), OmegaVerdict::SovereignParadox);
    }

    #[test]
    fn test_critical_point() {
        let d = SymmetryBreakData {
            full_symmetry_dim: 3,
            residual_symmetry_dim: 3,
            order_parameter: 0.01,
            control_parameter: 1.01,
            critical_value: 1.0,
        };
        assert!(matches!(d.classify(), PhaseClassification::Critical));
        assert_eq!(d.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_indeterminate() {
        let d = SymmetryBreakData {
            full_symmetry_dim: 0,
            residual_symmetry_dim: 0,
            order_parameter: 0.0,
            control_parameter: 0.0,
            critical_value: 0.0,
        };
        assert_eq!(d.to_verdict(), OmegaVerdict::Void);
    }

    #[test]
    fn test_goldstone_count() {
        let d = SymmetryBreakData {
            full_symmetry_dim: 8,
            residual_symmetry_dim: 3,
            order_parameter: 1.0,
            control_parameter: 0.1,
            critical_value: 1.0,
        };
        assert_eq!(d.goldstone_count(), 5);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta20::character(), "Giordano");
        assert_eq!(Meta20::level(), 20);
    }
}
