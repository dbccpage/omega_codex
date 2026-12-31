//! # Born Deviation Types — Ontology Layer
//!
//! This module consolidates Born rule deviation result types used across the
//! Ascent Tower. Each variant represents a genuinely different measurement
//! context for comparing L1 framework predictions to standard quantum mechanics.
//!
//! ## Variant Summary
//!
//! | Type | Context | Fields |
//! |------|---------|--------|
//! | `BellBornDeviation` | Bell/CHSH graph test | graph_size, scalar p_l1/p_qm, deviation |
//! | `FalsificationBornDeviation` | Full vertex enumeration | n, max/mean deviation, Vec probabilities |
//!
//! ## Source Lambdas
//!
//! - `BellBornDeviation`: Originally `BornDeviationResult` in `l028/bell_tsirelson.rs`
//! - `FalsificationBornDeviation`: Originally `BornDeviationResult` in `l028/falsification.rs`

// ============================================================================
// 1. BellBornDeviation — Bell/CHSH Graph Context
// ============================================================================

/// Result of Born rule deviation test in a Bell/CHSH graph context.
///
/// Compares L1 framework probability with quantum mechanical prediction
/// for a single graph configuration. Used in Bell violation tests.
///
/// Originally `BornDeviationResult` in `l028/bell_tsirelson.rs`.
#[derive(Debug, Clone)]
pub struct BellBornDeviation {
    /// Size of the Bell graph (number of nodes in the path).
    pub graph_size: usize,
    /// L1 framework probability for the measured outcome.
    pub p_l1: f64,
    /// Quantum mechanical probability for the measured outcome.
    pub p_qm: f64,
    /// Absolute deviation |p_l1 - p_qm|.
    pub deviation: f64,
}

// ============================================================================
// 2. FalsificationBornDeviation — Full Vertex Enumeration Context
// ============================================================================

/// Result of Born rule deviation test via full vertex enumeration.
///
/// Compares L1 framework probabilities with QM probabilities across all
/// vertices of an odd ring graph. Used for Planck-scale falsifiability tests.
///
/// Originally `BornDeviationResult` in `l028/falsification.rs`.
#[derive(Debug, Clone)]
pub struct FalsificationBornDeviation {
    /// Graph size (odd ring).
    pub n: usize,
    /// Maximum deviation max_x |P_l1(x) - P_qm(x)|.
    pub max_deviation: f64,
    /// Mean deviation across all vertices.
    pub mean_deviation: f64,
    /// L1 probabilities at each vertex.
    pub p_l1: Vec<f64>,
    /// QM probabilities at each vertex (from ground state).
    pub p_qm: Vec<f64>,
}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bell_born_deviation_construction() {
        let result = BellBornDeviation {
            graph_size: 5,
            p_l1: 0.45,
            p_qm: 0.50,
            deviation: 0.05,
        };
        assert_eq!(result.graph_size, 5);
        assert!((result.deviation - 0.05).abs() < 1e-10);
    }

    #[test]
    fn test_falsification_born_deviation_construction() {
        let result = FalsificationBornDeviation {
            n: 5,
            max_deviation: 0.02,
            mean_deviation: 0.01,
            p_l1: vec![0.2, 0.2, 0.2, 0.2, 0.2],
            p_qm: vec![0.19, 0.21, 0.2, 0.2, 0.2],
        };
        assert_eq!(result.n, 5);
        assert_eq!(result.p_l1.len(), 5);
    }
}
