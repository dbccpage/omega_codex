//! --- yaml
//! title: Meta 14
//! file_name: meta_14.rs
//! status: Coal
//! invariance_level: Tier 10
//! logic_system: Meta Verification
//! substrate: Rust
//! version: 1
//! ---

//! # Meta-14: Magic Gap (Charon) — Spectral Gap Detector
//!
//! Category: C*-algebras. Objects are self-adjoint operators (Hamiltonians)
//! with discrete spectrum. The spectral gap Δ = E₁ - E₀ is the fundamental
//! invariant: nonzero gap means stability, zero gap means criticality.
//!
//! FSP question: "Is the spectral gap nonzero?"
//!
//! Free functor (UP): Embed eigenvalues into a SpectralData structure.
//! Forgetful functor (DOWN): Project to (gap, classification).
//! Monad: The "gap check" monad — compute and cache spectral decomposition.

use crate::ascent::theory::metas::meta_10::anomalon::OmegaVerdict;
use crate::ascent::{AscentLevel, FspView};

// ============================================================================
// Object: SpectralData
// ============================================================================

/// Spectral data of a self-adjoint operator: ordered eigenvalues + gap analysis.
///
/// The eigenvalues are stored in ascending order. The magic gap is E₁ - E₀.
/// Degeneracy of the ground state indicates spontaneous symmetry breaking.
#[derive(Debug, Clone)]
pub struct SpectralData {
    /// Eigenvalues in ascending order.
    pub eigenvalues: Vec<f64>,
}

/// Classification of the spectral gap.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum GapClassification {
    /// Δ > threshold: gapped (stable, topologically protected).
    Gapped { gap: f64 },
    /// Δ < threshold: gapless / critical (scale-invariant, CFT behavior).
    Gapless { gap: f64 },
    /// Ground state is degenerate (multiple eigenvalues at E₀).
    Degenerate { degeneracy: usize, gap_above: f64 },
    /// Insufficient data to determine gap.
    Indeterminate,
}

/// Threshold below which the gap is considered "zero" (numerical tolerance).
const GAP_THRESHOLD: f64 = 1e-10;

impl SpectralData {
    /// Create spectral data from a set of eigenvalues.
    /// The eigenvalues are sorted internally.
    pub fn from_eigenvalues(mut eigenvalues: Vec<f64>) -> Self {
        eigenvalues.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
        Self { eigenvalues }
    }

    /// The ground state energy E₀.
    pub fn ground_state_energy(&self) -> Option<f64> {
        self.eigenvalues.first().copied()
    }

    /// The spectral gap Δ = E₁ - E₀.
    pub fn spectral_gap(&self) -> Option<f64> {
        if self.eigenvalues.len() < 2 {
            return None;
        }
        Some(self.eigenvalues[1] - self.eigenvalues[0])
    }

    /// Count ground-state degeneracy (number of eigenvalues within GAP_THRESHOLD of E₀).
    pub fn ground_degeneracy(&self) -> usize {
        match self.ground_state_energy() {
            None => 0,
            Some(e0) => self
                .eigenvalues
                .iter()
                .take_while(|&&e| (e - e0).abs() < GAP_THRESHOLD)
                .count(),
        }
    }

    /// Classify the spectral gap.
    pub fn classify(&self) -> GapClassification {
        match self.spectral_gap() {
            None => GapClassification::Indeterminate,
            Some(gap) => {
                let deg = self.ground_degeneracy();
                if deg > 1 {
                    // Find gap above the degenerate ground state
                    let e0 = self.eigenvalues[0];
                    let gap_above = self
                        .eigenvalues
                        .iter()
                        .find(|&&e| (e - e0).abs() >= GAP_THRESHOLD)
                        .map(|e| e - e0)
                        .unwrap_or(0.0);
                    GapClassification::Degenerate {
                        degeneracy: deg,
                        gap_above,
                    }
                } else if gap.abs() < GAP_THRESHOLD {
                    GapClassification::Gapless { gap }
                } else {
                    GapClassification::Gapped { gap }
                }
            }
        }
    }

    /// Project to OmegaVerdict.
    ///
    /// Gapped → Diamond (stable, protected).
    /// Gapless → Goo (critical, needs RG flow).
    /// Degenerate → SovereignParadox (symmetry-broken ground state).
    /// Indeterminate → Void.
    pub fn to_verdict(&self) -> OmegaVerdict {
        match self.classify() {
            GapClassification::Gapped { .. } => OmegaVerdict::Diamond,
            GapClassification::Gapless { .. } => OmegaVerdict::Goo,
            GapClassification::Degenerate { .. } => OmegaVerdict::SovereignParadox,
            GapClassification::Indeterminate => OmegaVerdict::Void,
        }
    }

    /// Gelfand spectrum radius: max |eigenvalue|.
    pub fn spectral_radius(&self) -> f64 {
        self.eigenvalues
            .iter()
            .map(|e| e.abs())
            .fold(0.0_f64, f64::max)
    }
}

// ============================================================================
// AscentLevel Implementation
// ============================================================================

/// Meta-14: Magic Gap — Charon (ferryman across the spectral divide).
pub struct Meta14;

impl AscentLevel for Meta14 {
    type Object = SpectralData;

    fn character() -> &'static str {
        "Charon"
    }

    fn level() -> u8 {
        14
    }
}

impl Meta14 {
    /// Lift eigenvalues into SpectralData.
    pub fn lift(eigenvalues: Vec<f64>) -> SpectralData {
        SpectralData::from_eigenvalues(eigenvalues)
    }

    /// Project to gap classification.
    pub fn forget(data: &SpectralData) -> GapClassification {
        data.classify()
    }

    /// FSP reduction at this level.
    pub fn fsp_reduction(data: &SpectralData) -> FspView {
        let gap = data.spectral_gap();
        let classification = data.classify();
        FspView {
            level: 14,
            character: "Charon",
            description: format!(
                "spectral gap = {:?}, classification = {:?}, spectral radius = {:.6}",
                gap,
                classification,
                data.spectral_radius(),
            ),
            classification: None,
            problem: None,
        }
    }
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_gapped_spectrum() {
        let data = SpectralData::from_eigenvalues(vec![0.0, 1.0, 2.0, 3.0]);
        assert_eq!(data.spectral_gap(), Some(1.0));
        assert!(
            matches!(data.classify(), GapClassification::Gapped { gap } if (gap - 1.0).abs() < 1e-12)
        );
        assert_eq!(data.to_verdict(), OmegaVerdict::Diamond);
    }

    #[test]
    fn test_gapless_spectrum() {
        let data = SpectralData::from_eigenvalues(vec![0.0, 1e-15, 1.0, 2.0]);
        assert!(matches!(data.classify(), GapClassification::Gapless { .. }));
        assert_eq!(data.to_verdict(), OmegaVerdict::Goo);
    }

    #[test]
    fn test_degenerate_ground_state() {
        let data = SpectralData::from_eigenvalues(vec![0.0, 0.0, 0.0, 1.0]);
        assert_eq!(data.ground_degeneracy(), 3);
        assert!(matches!(
            data.classify(),
            GapClassification::Degenerate { degeneracy: 3, .. }
        ));
        assert_eq!(data.to_verdict(), OmegaVerdict::SovereignParadox);
    }

    #[test]
    fn test_indeterminate_single_eigenvalue() {
        let data = SpectralData::from_eigenvalues(vec![5.0]);
        assert_eq!(data.spectral_gap(), None);
        assert!(matches!(data.classify(), GapClassification::Indeterminate));
        assert_eq!(data.to_verdict(), OmegaVerdict::Void);
    }

    #[test]
    fn test_eigenvalues_sorted() {
        let data = SpectralData::from_eigenvalues(vec![3.0, 1.0, 2.0, 0.0]);
        assert_eq!(data.eigenvalues, vec![0.0, 1.0, 2.0, 3.0]);
    }

    #[test]
    fn test_spectral_radius() {
        let data = SpectralData::from_eigenvalues(vec![-5.0, -1.0, 0.0, 3.0]);
        assert!((data.spectral_radius() - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_ascent_level() {
        assert_eq!(Meta14::character(), "Charon");
        assert_eq!(Meta14::level(), 14);
    }
}
