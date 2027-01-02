//! # L014_2 — Constrained Optimization
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Variational Calculus
//! substrate: Rust
//!
//! Extracted from L014 to maintain primitive purity.
//! Operations concerning constrained optimization and stationarity conditions.
//!
//! Tower bridges:
//!   down → l005 (gradients)

/// Lagrange multiplier condition: ∇f = λ∇g (stationarity of f s.t. g=0).
/// Returns residual ‖∇f - λ∇g‖ for given λ.
pub fn lagrange_residual(grad_f: &[f64], grad_g: &[f64], lambda: f64) -> f64 {
    grad_f
        .iter()
        .zip(grad_g)
        .map(|(df, dg)| (df - lambda * dg).powi(2))
        .sum::<f64>()
        .sqrt()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_exact_stationarity_zero_residual() {
        // If ∇f = λ∇g exactly, residual = 0
        let grad_f = vec![2.0, 4.0, 6.0];
        let grad_g = vec![1.0, 2.0, 3.0];
        let lambda = 2.0;
        let r = lagrange_residual(&grad_f, &grad_g, lambda);
        assert!(r.abs() < 1e-15);
    }

    #[test]
    fn test_nonzero_residual() {
        // ∇f = [3, 4], ∇g = [1, 0], λ = 3 → residual = |[0, 4]| = 4
        let grad_f = vec![3.0, 4.0];
        let grad_g = vec![1.0, 0.0];
        let r = lagrange_residual(&grad_f, &grad_g, 3.0);
        assert!((r - 4.0).abs() < 1e-12);
    }

    #[test]
    fn test_residual_nonnegative() {
        let grad_f = vec![1.0, -2.0, 3.0];
        let grad_g = vec![0.5, -1.0, 1.5];
        let r = lagrange_residual(&grad_f, &grad_g, 0.0);
        assert!(r >= 0.0);
    }

    #[test]
    fn test_circle_constraint_optimum() {
        // Maximize f = x + y on circle x² + y² = 1
        // At optimum: ∇f = [1,1], ∇g = [2x,2y] = [√2, √2], λ = 1/√2
        let s = 1.0 / 2.0_f64.sqrt();
        let grad_f = vec![1.0, 1.0];
        let grad_g = vec![2.0 * s, 2.0 * s];
        let lambda = s;
        let r = lagrange_residual(&grad_f, &grad_g, lambda);
        assert!(r < 1e-12);
    }
}
