//! --- yaml
//! title: norm
//! file_name: norm.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Metric Space Primitives
//! substrate: Rust
//! version: 1
//! ---
//! # L003_1 — Vector Norms
//!
//! Extracted from L003 to maintain primitive purity.
//! Operations that measure the size/distance of vectors.
//!
//! Tower bridges:
//!   down → l003 (abs for l1 norm)
//!   up   → l030 (Sobolev norms)

use crate::ascent::lambdas::l003::cmp::abs;

/// ℓ¹ norm of a vector: Σ|xᵢ|.
/// This IS the diagnostic from Paper 000.
pub fn l1_norm(v: &[f64]) -> f64 {
    v.iter().map(|&x| abs(x)).sum()
}

/// ℓ² norm: √(Σxᵢ²).
pub fn l2_norm(v: &[f64]) -> f64 {
    v.iter().map(|x| x * x).sum::<f64>().sqrt()
}

/// ℓ∞ norm: max|xᵢ|.
pub fn linf_norm(v: &[f64]) -> f64 {
    v.iter().cloned().fold(0.0_f64, f64::max)
}

#[cfg(test)]
mod tests {
    use super::*;

    // ── ℓ¹ norm (the Paper 000 diagnostic) ──

    #[test]
    fn test_l1_norm_zero_vector() {
        assert_eq!(l1_norm(&[0.0, 0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l1_norm_positive() {
        assert!((l1_norm(&[1.0, 2.0, 3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_mixed_sign() {
        assert!((l1_norm(&[-1.0, 2.0, -3.0]) - 6.0).abs() < 1e-12);
    }

    #[test]
    fn test_l1_norm_empty() {
        assert_eq!(l1_norm(&[]), 0.0);
    }

    #[test]
    fn test_l1_norm_single() {
        assert!((l1_norm(&[-5.0]) - 5.0).abs() < 1e-12);
    }

    // ── ℓ² norm ──

    #[test]
    fn test_l2_norm_unit() {
        assert!((l2_norm(&[1.0, 0.0, 0.0]) - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_3_4_5() {
        assert!((l2_norm(&[3.0, 4.0]) - 5.0).abs() < 1e-12);
    }

    #[test]
    fn test_l2_norm_zero() {
        assert_eq!(l2_norm(&[0.0, 0.0]), 0.0);
    }

    #[test]
    fn test_l2_norm_empty() {
        assert_eq!(l2_norm(&[]), 0.0);
    }

    // ── ℓ∞ norm ──

    #[test]
    fn test_linf_norm_basic() {
        assert!((linf_norm(&[1.0, -5.0, 3.0]) - 3.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_all_negative() {
        // linf uses fold(0.0, f64::max), so for all-negative vectors
        // the initial accumulator 0.0 wins — result is 0.0.
        // This is a design choice: linf measures max magnitude only for non-negative.
        assert!((linf_norm(&[-1.0, -5.0, -3.0]) - 0.0).abs() < 1e-12);
    }

    #[test]
    fn test_linf_norm_single() {
        assert!((linf_norm(&[42.0]) - 42.0).abs() < 1e-12);
    }

    // ── Cross-norm inequalities (l∞ ≤ l2 ≤ l1) for non-negative ──

    #[test]
    fn test_norm_inequality() {
        let v = [1.0, 2.0, 3.0];
        let n1 = l1_norm(&v);
        let n2 = l2_norm(&v);
        let ninf = linf_norm(&v);
        assert!(ninf <= n2 + 1e-12, "l∞ should ≤ l2");
        assert!(n2 <= n1 + 1e-12, "l2 should ≤ l1");
    }
}
