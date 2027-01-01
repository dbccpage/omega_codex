//! --- yaml
//! title: diff
//! file_name: diff.rs
//! status: Coal
//! invariance_level: Tier 0
//! logic_system: Complex Differentiation
//! substrate: Rust
//! version: 1
//! ---
//! # L009_1 — Complex Differentiation
//!
//! Extracted from L009 (complex arithmetic) — complex differentiation
//! is a distinct operator (ℂⁿ → ℂᵐ vector calculus over ℂ).
//!
//! Tower bridges:
//!   down → l009 (C64)
//!   up   → l023_1 (Lefschetz thimble Jacobian)

use crate::ascent::lambdas::l009::complex::C64;

/// Compute the complex gradient ∂f/∂z_i using finite differences.
pub fn complex_gradient<F: Fn(&[C64]) -> C64>(f: F, z: &[C64], h: f64) -> Vec<C64> {
    let n = z.len();
    let mut grad = vec![C64::ZERO; n];
    let mut zp = z.to_vec();
    let mut zm = z.to_vec();
    let two_h = C64::new(2.0 * h, 0.0);
    for i in 0..n {
        zp[i] = z[i] + C64::new(h, 0.0);
        zm[i] = z[i] - C64::new(h, 0.0);
        grad[i] = (f(&zp) - f(&zm)) / two_h;
        zp[i] = z[i];
        zm[i] = z[i];
    }
    grad
}

/// Compute the complex Jacobian of a vector-valued complex function.
pub fn complex_jacobian<F: Fn(&[C64]) -> Vec<C64>>(f: F, z: &[C64], h: f64) -> Vec<Vec<C64>> {
    let fz = f(z);
    let m = fz.len();
    let n = z.len();
    let mut j = vec![vec![C64::ZERO; n]; m];
    let mut zp = z.to_vec();
    let mut zm = z.to_vec();
    let two_h = C64::new(2.0 * h, 0.0);
    for col in 0..n {
        zp[col] = z[col] + C64::new(h, 0.0);
        zm[col] = z[col] - C64::new(h, 0.0);
        let fp = f(&zp);
        let fm = f(&zm);
        for row in 0..m {
            j[row][col] = (fp[row] - fm[row]) / two_h;
        }
        zp[col] = z[col];
        zm[col] = z[col];
    }
    j
}

#[cfg(test)]
mod tests {
    use super::*;

    const H: f64 = 1e-7;
    const EPS: f64 = 1e-5;

    #[test]
    fn test_gradient_linear() {
        // f(z) = 2z₀ + 3z₁, gradient = [2, 3]
        let f = |z: &[C64]| -> C64 { C64::new(2.0, 0.0) * z[0] + C64::new(3.0, 0.0) * z[1] };
        let z = vec![C64::new(1.0, 0.0), C64::new(1.0, 0.0)];
        let grad = complex_gradient(f, &z, H);
        assert!((grad[0].re - 2.0).abs() < EPS);
        assert!((grad[0].im).abs() < EPS);
        assert!((grad[1].re - 3.0).abs() < EPS);
        assert!((grad[1].im).abs() < EPS);
    }

    #[test]
    fn test_gradient_quadratic() {
        // f(z) = z₀², gradient at z₀=3 should be 2*3 = 6
        let f = |z: &[C64]| -> C64 { z[0] * z[0] };
        let z = vec![C64::new(3.0, 0.0)];
        let grad = complex_gradient(f, &z, H);
        assert!((grad[0].re - 6.0).abs() < EPS);
        assert!((grad[0].im).abs() < EPS);
    }

    #[test]
    fn test_jacobian_identity() {
        // f(z) = z (identity map), Jacobian = I
        let f = |z: &[C64]| -> Vec<C64> { z.to_vec() };
        let z = vec![C64::new(1.0, 2.0), C64::new(3.0, 4.0)];
        let j = complex_jacobian(f, &z, H);
        // Diagonal = 1, off-diagonal = 0
        assert!((j[0][0].re - 1.0).abs() < EPS);
        assert!((j[0][1].re).abs() < EPS);
        assert!((j[1][0].re).abs() < EPS);
        assert!((j[1][1].re - 1.0).abs() < EPS);
    }

    #[test]
    fn test_jacobian_scaling() {
        // f(z) = [2*z₀, 3*z₁], Jacobian = diag(2, 3)
        let f =
            |z: &[C64]| -> Vec<C64> { vec![C64::new(2.0, 0.0) * z[0], C64::new(3.0, 0.0) * z[1]] };
        let z = vec![C64::new(1.0, 0.0), C64::new(1.0, 0.0)];
        let j = complex_jacobian(f, &z, H);
        assert!((j[0][0].re - 2.0).abs() < EPS);
        assert!((j[1][1].re - 3.0).abs() < EPS);
        assert!((j[0][1].re).abs() < EPS);
        assert!((j[1][0].re).abs() < EPS);
    }
}
