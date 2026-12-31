// --- yaml
// title: k21_extended_tqft
// file_name: k21_extended_tqft.rs
// file_location: ~/anomalon/anomalon_kernel/omega_core/src/ascent/kernel/k21_extended_tqft.rs
// status: Diamond
// invariance_level: Tier 16
// logic_system: Subobject Classifier (Omega)
// substrate: Rust
// ---

#![deny(unsafe_code)]

use crate::ascent::PresheafSimplex;

/// An evaluator for measuring the volume/area of higher simplicial combinations
/// during the Autopoietic Iterator (009) ascent.
pub trait ExtendedTQFTEvaluator<F> {
    /// Determines if the current simplex structure permits linear conjugacy (1D obstruction check).
    fn prohibits_linear_conjugacy(&self) -> bool;

    /// Computes the Wasserstein transport cost for this simplex.
    fn wasserstein_1_transport_cost(&self) -> f64;
}

impl<F> ExtendedTQFTEvaluator<F> for PresheafSimplex<F> {
    fn prohibits_linear_conjugacy(&self) -> bool {
        match self {
            // Paper 000: Linear configurations exhibit 0 second fundamental form curvature.
            PresheafSimplex::Zero(_) => false,
            // 1-morphisms have 1D paths but NO curvature surface mathematically.
            PresheafSimplex::One(_, _, _) => false,
            // Paper 000 Theorem 3.1: Nonlinear projection introduces curvature resolving to a surface.
            // Because the evaluation space forms a surface (it has area), it is strictly NON-LINEAR.
            PresheafSimplex::Two(_, _, _, area) => *area > 0.0,
            PresheafSimplex::Three(_, _, _, _, volume) => *volume > 0.0,
        }
    }

    fn wasserstein_1_transport_cost(&self) -> f64 {
        // As defined in paper 009, this evaluates the l1 discrepancy.
        use crate::ascent::algebra::lambdas::l089::CohomologicalAscent;
        self.l1_coboundary_defect()
    }
}
