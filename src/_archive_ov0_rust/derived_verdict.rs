//! --- yaml
//! title: derived_verdict
//! file_name: derived_verdict.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/catkit/derived_verdict.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---
//!
//! # Derived Verdict — Enriched verdict preserving homological structure
//!
//! Does not collapse to the 4-symbol OmegaVerdict; keeps graded Betti numbers,
//! Euler sign, H² obstruction, and optional spectral page data. `decategorify()`
//! recovers the aggressive boundary projection for backward compatibility.

use super::anomalon::OmegaVerdict;
use super::heyting::HeytingValue;
use std::collections::BTreeMap;

// ============================================================================
// SpectralSnapshot
// ============================================================================

/// Serializable summary of a spectral sequence page (e.g. E_1): bidegree (p, q) → rank.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct SpectralSnapshot {
    /// (p, q) → rank. Sparse; only non-zero entries.
    pub bidegree_rank: BTreeMap<(i32, i32), usize>,
}

impl SpectralSnapshot {
    pub fn new() -> Self {
        Self {
            bidegree_rank: BTreeMap::new(),
        }
    }

    pub fn with_entry(mut self, p: i32, q: i32, rank: usize) -> Self {
        if rank > 0 {
            self.bidegree_rank.insert((p, q), rank);
        }
        self
    }
}

// ============================================================================
// DerivedVerdict
// ============================================================================

/// Enriched verdict that preserves graded homology instead of collapsing to 4 symbols.
///
/// - `graded_betti`: (even, odd) Betti numbers per degree (H_0, H_1, ...).
/// - `euler_sign`: Euler characteristic of the fermionic complex.
/// - `h2_obstruction`: dim H² (higher obstruction).
/// - `n_frustrated_cycles`: cycles carrying non-trivial Z₂ phase.
/// - `n_total_cycles`: total independent cycles (dim H¹).
/// - `decategorify()`: recover OmegaVerdict (Diamond/Coal/Goo/Void) from global_truth + cocycle.
#[derive(Clone, Debug)]
pub struct DerivedVerdict {
    /// Graded Betti numbers by degree: index 0 = H_0 (even, odd), index 1 = H_1, etc.
    pub graded_betti: Vec<(usize, usize)>,
    /// Euler characteristic of the fermionic complex (sign-weighted).
    pub euler_sign: i64,
    /// dim H² (higher obstruction layer).
    pub h2_obstruction: usize,
    /// Number of independent cycles with non-trivial Z₂ phase.
    pub n_frustrated_cycles: usize,
    /// Total number of independent H¹ cycles.
    pub n_total_cycles: usize,
    /// Optional E_1 (or other) spectral page snapshot.
    pub spectral_page: Option<SpectralSnapshot>,
    /// Free-fermion partition function Z_free (when weighted complex available).
    pub z_free: Option<f64>,
    /// η-invariant: spectral asymmetry of K (when available).
    pub eta_invariant: Option<i32>,
    /// Number of topologically protected zero modes (when available).
    pub n_zero_modes: Option<usize>,
    /// Interaction correction Z_exact / Z_free (when available).
    pub interaction_ratio: Option<f64>,
    /// Cached for decategorify: was the cocycle trivial (H¹ = 0)?
    cocycle_trivial: bool,
    /// Cached for decategorify: global Heyting value (Top/Bot/Many).
    global_truth: HeytingValue,
}

impl DerivedVerdict {
    pub fn new(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self::new_with_physical(
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            None,
            None,
            None,
            None,
            cocycle_trivial,
            global_truth,
        )
    }

    /// Constructor including optional physical invariants (Z_free, η, zero modes, interaction ratio).
    pub fn new_with_physical(
        graded_betti: Vec<(usize, usize)>,
        euler_sign: i64,
        h2_obstruction: usize,
        n_frustrated_cycles: usize,
        n_total_cycles: usize,
        spectral_page: Option<SpectralSnapshot>,
        z_free: Option<f64>,
        eta_invariant: Option<i32>,
        n_zero_modes: Option<usize>,
        interaction_ratio: Option<f64>,
        cocycle_trivial: bool,
        global_truth: HeytingValue,
    ) -> Self {
        Self {
            graded_betti,
            euler_sign,
            h2_obstruction,
            n_frustrated_cycles,
            n_total_cycles,
            spectral_page,
            z_free,
            eta_invariant,
            n_zero_modes,
            interaction_ratio,
            cocycle_trivial,
            global_truth,
        }
    }

    /// Recover the 4-symbol boundary verdict (backward compatibility).
    pub fn decategorify(&self) -> OmegaVerdict {
        match self.global_truth {
            HeytingValue::Bot => OmegaVerdict::Void,
            HeytingValue::Many => OmegaVerdict::Goo,
            HeytingValue::Top => {
                if self.cocycle_trivial {
                    OmegaVerdict::Diamond
                } else {
                    OmegaVerdict::Coal
                }
            }
        }
    }
}
