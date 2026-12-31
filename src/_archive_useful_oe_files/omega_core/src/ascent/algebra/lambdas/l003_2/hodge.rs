//! --- yaml
//! title: hodge
//! file_name: hodge.rs
//! status: Goo
//! invariance_level: Tier 8
//! logic_system: Differential Geometry
//! substrate: Rust
//! version: 1
//! ---
//! # L003_2 — Hodge Decomposition Algorithms
//!
//! Exposes finite graph L2 Hodge decomposition separating exact vs harmonic cochains.
//! The harmonic cochains are equivalent to the space of circulations.
//!

use nalgebra::{DMatrix, DVector};

/// Decomposes a 1-cochain (defect field) delta into exact and harmonic components via L2 graph projection.
///
/// `d0`: Signed incidence matrix |E| × |V|.
/// `delta`: 1-cochain vector |E| × 1.
///
/// Returns `(delta_ex, delta_harm)` where:
/// `delta_ex = d0 * f`
/// `delta_harm = delta - delta_ex`
/// Both vectors are |E| × 1.
pub fn l2_hodge_decomposition(
    d0: &DMatrix<f64>,
    delta: &DVector<f64>,
) -> (DVector<f64>, DVector<f64>) {
    let d0_t = d0.transpose();

    // Graph Laplacian (0-forms): Delta_0 = d0^T * d0
    // Operating on C^0 (vertices).
    let delta_0 = &d0_t * d0;

    // Poisson target (divergence of the defect field): rho = d0^T * delta
    let rho = &d0_t * delta;

    // Solve Delta_0 * f = rho using pseudo-inverse via SVD
    let svd = delta_0.svd(true, true);

    // We provide a small tolerance for singular values
    let f = svd
        .solve(&rho, 1e-10)
        .unwrap_or_else(|_| DVector::zeros(d0.ncols()));

    // The exact component is the gradient of the potential f
    let delta_ex = d0 * f;

    // The harmonic/co-closed component is the remainder
    let delta_harm = delta - &delta_ex;

    (delta_ex, delta_harm)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_l2_hodge_decomposition_triangle() {
        // Triangle graph: 3 vertices, 3 edges.
        // V = {0, 1, 2}
        // E = { (0,1), (1,2), (2,0) }

        let mut d0 = DMatrix::<f64>::zeros(3, 3);
        // Edge 0: 0 -> 1
        d0[(0, 0)] = -1.0;
        d0[(0, 1)] = 1.0;
        // Edge 1: 1 -> 2
        d0[(1, 1)] = -1.0;
        d0[(1, 2)] = 1.0;
        // Edge 2: 2 -> 0
        d0[(2, 2)] = -1.0;
        d0[(2, 0)] = 1.0;

        // Single defect on Edge 0
        let delta = DVector::from_vec(vec![1.0, 0.0, 0.0]);

        let (delta_ex, delta_harm) = l2_hodge_decomposition(&d0, &delta);

        // The harmonic component of a single unit defect on a C_3 graph should distribute
        // uniformly if the cycle supports it. In this case, delta_harm = (1/3, 1/3, 1/3)
        // because the cycle vector is (1, 1, 1).
        assert!((delta_harm[0] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[1] - 1.0 / 3.0).abs() < 1e-10);
        assert!((delta_harm[2] - 1.0 / 3.0).abs() < 1e-10);

        // Check delta_ex + delta_harm = delta
        for i in 0..3 {
            assert!((delta_ex[i] + delta_harm[i] - delta[i]).abs() < 1e-10);
        }
    }
}
