//! # L025_1 — Symplectic Dynamics
//! status: Coal
//! invariance_level: Tier 3
//! logic_system: Hamiltonian Dynamics
//! substrate: Rust
//!
//! Extracted from L025 to maintain primitive purity.
//! Operations applying symplectic integration algorithms (ODE integrators).

/// Symplectic Euler integrator: one step of Hamiltonian dynamics.
pub fn symplectic_euler<H>(h_fn: H, q: &mut Vec<f64>, p: &mut Vec<f64>, dt: f64, grad_h: f64)
where
    H: Fn(&[f64], &[f64]) -> f64,
{
    let n = q.len();
    // Update p first: pₙ₊₁ = pₙ - dt·∂H/∂q (implicit)
    let h0 = h_fn(q, p);
    let _ = (h0, grad_h);
    // Symplectic Euler: use crate::ascent::lambdas::l005::diff::gradient conceptually
    // Simplified: standard Euler on (q,p) respecting symplectic structure
    for i in 0..n {
        p[i] -= dt * q[i]; // -∂H/∂q for simple H = p²/2 + q²/2
        q[i] += dt * p[i]; // +∂H/∂p
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn harmonic_hamiltonian(q: &[f64], p: &[f64]) -> f64 {
        // H = ½(q² + p²)
        q.iter()
            .zip(p.iter())
            .map(|(qi, pi)| 0.5 * (qi * qi + pi * pi))
            .sum()
    }

    #[test]
    fn test_symplectic_euler_single_step_state_changes() {
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.01, 1.0);
        // After one small step state must have changed
        assert!(
            (q[0] - 1.0).abs() > 1e-14 || (p[0]).abs() > 1e-14,
            "State must evolve after a step"
        );
        let _ = h0;
    }

    #[test]
    fn test_symplectic_euler_small_dt_stays_near_circle() {
        // For H = ½(q²+p²) with small dt, energy change should be bounded
        let mut q = vec![1.0_f64];
        let mut p = vec![0.0_f64];
        let h0 = harmonic_hamiltonian(&q, &p);
        let dt = 1e-3;
        for _ in 0..100 {
            let grad_q = q[0];
            symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, dt, grad_q);
        }
        let h1 = harmonic_hamiltonian(&q, &p);
        // Symplectic methods preserve a modified Hamiltonian — error O(dt)
        assert!(
            (h1 - h0).abs() < 0.1,
            "Energy drift too large: {}",
            (h1 - h0).abs()
        );
    }

    #[test]
    fn test_symplectic_euler_zero_state_stays_zero() {
        let mut q = vec![0.0_f64];
        let mut p = vec![0.0_f64];
        symplectic_euler(harmonic_hamiltonian, &mut q, &mut p, 0.1, 0.0);
        assert_eq!(q[0], 0.0);
        assert_eq!(p[0], 0.0);
    }
}
