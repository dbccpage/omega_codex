//! # Double Slit Experiment Types — Ontology Layer
//!
//! This module consolidates double-slit interference result types used across
//! the Ascent Tower. Each variant represents a different measurement context.
//!
//! ## Variant Summary
//!
//! | Type | Context | Key Fields |
//! |------|---------|------------|
//! | `DoubleSlitResult` | Quantum walk interference | max_constructive/destructive, probs |
//! | `FalsificationDoubleSlitResult` | L1 vs QM comparison | pattern_l1/qm, deviations |
//!
//! ## Source Lambdas
//!
//! - `DoubleSlitResult`: Originally in `l058/double_slit_l1.rs`
//! - `FalsificationDoubleSlitResult`: Originally `DoubleSlitResult` in `l028/falsification.rs`

// ============================================================================
// 1. DoubleSlitResult — Quantum Walk Interference
// ============================================================================

/// Result of a double-slit experiment using quantum walk formalism.
///
/// Compares coherent (both-slits-open) quantum evolution against
/// incoherent classical mixture (single-slit distributions).
///
/// Originally in `l058/double_slit_l1.rs`.
#[derive(Debug, Clone)]
pub struct DoubleSlitResult {
    /// Maximum constructive interference: max(P_quantum - P_classical).
    pub max_constructive: f64,
    /// Maximum destructive interference: min(P_quantum - P_classical).
    pub max_destructive: f64,
    /// Whether measurable interference was detected.
    pub has_interference: bool,
    /// Probability distribution from coherent (both-slits) evolution.
    pub probs_quantum: Vec<(i64, f64)>,
    /// Probability distribution from incoherent (classical mixture) evolution.
    pub probs_classical: Vec<(i64, f64)>,
}

// ============================================================================
// 2. FalsificationDoubleSlitResult — L1 Framework vs QM Comparison
// ============================================================================

/// Result of double-slit interference test under L1 framework.
///
/// Compares L1 defect transport predictions with standard QM interference
/// pattern. Used for Planck-scale falsifiability tests.
///
/// Originally `DoubleSlitResult` in `l028/falsification.rs`.
#[derive(Debug, Clone)]
pub struct FalsificationDoubleSlitResult {
    /// Number of detector positions.
    pub n: usize,
    /// Interference pattern computed from L1 defect transport.
    pub pattern_l1: Vec<f64>,
    /// Standard QM interference pattern |psi_1 + psi_2|^2.
    pub pattern_qm: Vec<f64>,
    /// Maximum deviation between L1 and QM patterns.
    pub max_deviation: f64,
    /// Mean deviation across all detectors.
    pub mean_deviation: f64,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_double_slit_result() {
        let result = DoubleSlitResult {
            max_constructive: 0.15,
            max_destructive: -0.12,
            has_interference: true,
            probs_quantum: vec![(0, 0.3), (1, 0.2), (-1, 0.2)],
            probs_classical: vec![(0, 0.25), (1, 0.25), (-1, 0.25)],
        };
        assert!(result.has_interference);
    }

    #[test]
    fn test_falsification_double_slit_result() {
        let result = FalsificationDoubleSlitResult {
            n: 10,
            pattern_l1: vec![0.1; 10],
            pattern_qm: vec![0.1; 10],
            max_deviation: 0.0,
            mean_deviation: 0.0,
        };
        assert_eq!(result.n, 10);
        assert!(result.max_deviation < 1e-10);
    }
}
