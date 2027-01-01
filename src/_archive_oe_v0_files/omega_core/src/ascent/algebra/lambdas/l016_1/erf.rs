//! # L016_1 — Error Function
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Special Functions (Gaussian Integrals)
//! substrate: Rust
//!
//! Extracted from L016 to maintain primitive purity.
//! Core analytic function arising from integrating the Gaussian distribution.
//!
//! Tower bridges:
//!   up   → l018 (normal distribution CDF)

/// Error function erf(x) = (2/√π) ∫₀ˣ e^{-t²} dt. Via series for small x.
pub fn erf(x: f64) -> f64 {
    if x == 0.0 {
        return 0.0;
    }
    // Horner's method approximation (max error 1.5e-7)
    let t = 1.0 / (1.0 + 0.3275911 * x.abs());
    let poly = t
        * (0.254829592
            + t * (-0.284496736 + t * (1.421413741 + t * (-1.453152027 + t * 1.061405429))));
    let sign = if x < 0.0 { -1.0 } else { 1.0 };
    sign * (1.0 - poly * (-x * x).exp())
}

/// Complementary error function: erfc(x) = 1 - erf(x).
pub fn erfc(x: f64) -> f64 {
    1.0 - erf(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_erf_at_zero() {
        assert!((erf(0.0)).abs() < 1e-10);
    }

    #[test]
    fn test_erf_large_positive_approaches_one() {
        assert!((erf(5.0) - 1.0).abs() < 1e-6);
    }

    #[test]
    fn test_erf_antisymmetry() {
        // erf(-x) = -erf(x)
        for x in [0.5_f64, 1.0, 2.0] {
            assert!((erf(-x) + erf(x)).abs() < 1e-10, "antisymmetry at {}", x);
        }
    }

    #[test]
    fn test_erfc_complement_identity() {
        // erf(x) + erfc(x) = 1
        for x in [-1.0_f64, 0.0, 0.7, 2.5] {
            assert!(
                (erf(x) + erfc(x) - 1.0).abs() < 1e-10,
                "complement at {}",
                x
            );
        }
    }

    #[test]
    fn test_erf_known_value() {
        // erf(1) ≈ 0.8427007929 (Abramowitz & Stegun)
        assert!((erf(1.0) - 0.8427007929).abs() < 1e-5);
    }
}
