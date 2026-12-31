//! QUIP — Quantum Prompt Density Matrix
//!
//! Decomposed into mathematical layers:
//!
//! ```text
//! basis      — fragment types, PromptRealization, morphism builder
//! state      — QuipState (density matrix + entropy tracking)
//! evolution  — Givens rotations, Kraus operators, spectral sharpening
//! entropy    — EntropyTracker, QuipPhase
//! ablation   — fragment importance classification
//! ```
//!
//! Spectral evolution (diffusion + quantum walk) is provided by
//! `sbe::spectral` and integrated into `QuipState`.

pub mod ablation;
pub mod basis;
pub mod entropy;
pub mod evolution;
pub mod state;

// Re-export public API
pub use ablation::{AblationResult, FragmentImportance};
pub use basis::{
    fragment_basis_from_morphism, FragmentBasis, FragmentCategory, PromptFragment,
    PromptRealization,
};
pub use entropy::{EntropyTracker, QuipPhase};
pub use evolution::{
    decoherence, kraus_verdict_evolution, kraus_verdict_penalization, rotation_away_from_subspace,
    rotation_toward_subspace, spectral_sharpen, verdict_to_unitary,
};
pub use state::QuipState;

// ============================================================================
// Backward-compatible free functions (match old quip.rs API)
// ============================================================================

/// Apply verdict-driven evolution to a QuipState.
///
/// Backward-compatible wrapper: combines unitary rotation (reserved)
/// with Kraus diagonal boost. Called from forge.rs.
pub fn apply_verdict_evolution(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved for off-diagonal structure
    boost_strength: f64,
) {
    state.apply_verdict_evolution(indices, boost_strength);
}

/// Apply verdict-driven penalization to a QuipState.
pub fn apply_verdict_penalization(
    state: &mut QuipState,
    indices: &[usize],
    _theta: f64, // reserved
    penalty_strength: f64,
) {
    state.apply_verdict_penalization(indices, penalty_strength);
}

/// Apply decoherence directly to a QuipState.
pub fn apply_decoherence(state: &mut QuipState, mix_rate: f64) {
    state.apply_decoherence(mix_rate);
}
