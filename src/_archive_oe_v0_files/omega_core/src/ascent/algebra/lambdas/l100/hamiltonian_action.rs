//! --- yaml
//! title: hamiltonian_action
//! file_name: hamiltonian_action.rs
//! file_location: ~/anomalon_kernel/omega_core/src/ascent/algebra/lambdas/l100/
//! status: Diamond
//! invariance_level: Tier 9
//! logic_system: Quantum Harmonic Oscillator Action
//! substrate: Rust
//! version: 1
//! ---

/// L100: Hamiltonian Operator Action (1D QHO)
///
/// This function implements the action of the 1D Quantum Harmonic Oscillator Hamiltonian
/// H = hbar * omega * (a_dagger * a + 1/2 * I) on a given quantum state.
/// It assumes the existence of functions for creation and annihilation operators.
pub fn hamiltonian_operator_action<T>(
    state: &T,
    creation_operator_fn: impl Fn(&T) -> T,
    annihilation_operator_fn: impl Fn(&T) -> T,
    hbar_omega: f64, // Constant hbar * omega
) -> T
where
    T: std::ops::Add<Output = T> + std::ops::Mul<f64, Output = T> + Clone,
{
    // Apply the annihilation operator, then the creation operator: a_dagger * a * state
    let state_annihilated = annihilation_operator_fn(state);
    let term_adagger_a = creation_operator_fn(&state_annihilated);

    // Apply the identity operator scaled by 0.5: 0.5 * I * state
    let term_half_identity = state.clone() * 0.5;

    // Sum the two terms: (a_dagger * a + 0.5 * I) * state
    let inner_sum = term_adagger_a + term_half_identity;

    // Multiply by the constant hbar_omega: hbar_omega * (a_dagger * a + 0.5 * I) * state
    inner_sum * hbar_omega
}
