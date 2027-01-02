pub mod entropy;
pub mod meas;
pub mod radon_nikodym;

// Quantum measures (inlined from former l015_1 facade).
pub use crate::ascent::lambdas::l097::sbe::lanczos::{effective_rank, entropy_approx};

/// Von Neumann entropy of a density matrix (standalone version).
///
/// S(ρ) = −Σ λᵢ ln λᵢ ∈ [0, ln d].
pub fn von_neumann_entropy(
    rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix,
) -> f64 {
    rho.von_neumann_entropy()
}

/// Purity Tr(ρ²) ∈ [1/d, 1] (standalone version).
pub fn purity(rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix) -> f64 {
    rho.purity()
}

/// l₁-norm of coherence (standalone version).
pub fn l1_coherence(rho: &crate::ascent::lambdas::l097::sbe::density_matrix::DensityMatrix) -> f64 {
    rho.l1_coherence()
}
