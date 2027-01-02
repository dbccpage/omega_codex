//! # L019_1 — Random Walks
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Stochastic Processes
//! substrate: Rust
//!
//! Extracted from L019 to maintain primitive purity.
//! Represents the basic random walk process on the integers.

/// Simple random walk on ℤ: P(step right) = p, P(step left) = 1-p.
pub fn random_walk_mean(p: f64, steps: u32) -> f64 {
    (2.0 * p - 1.0) * steps as f64 // E[position after n steps] = n(2p-1)
}

pub fn random_walk_variance(p: f64, steps: u32) -> f64 {
    4.0 * p * (1.0 - p) * steps as f64 // Var = 4p(1-p)n
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_symmetric_walk_zero_mean() {
        // Fair coin (p=0.5): E[S_n] = n(2·0.5 - 1) = 0
        let mean = random_walk_mean(0.5, 100);
        assert!(mean.abs() < 1e-12);
    }

    #[test]
    fn test_biased_walk_mean() {
        // p=0.7, n=10: E = 10(2·0.7 - 1) = 10·0.4 = 4
        let mean = random_walk_mean(0.7, 10);
        assert!((mean - 4.0).abs() < 1e-12);
    }

    #[test]
    fn test_symmetric_walk_variance() {
        // p=0.5, n=100: Var = 4·0.5·0.5·100 = 100
        let var = random_walk_variance(0.5, 100);
        assert!((var - 100.0).abs() < 1e-12);
    }

    #[test]
    fn test_deterministic_walk_zero_variance() {
        // p=1 (always right): Var = 4·1·0·n = 0
        let var = random_walk_variance(1.0, 50);
        assert!(var.abs() < 1e-12);
        // p=0 (always left): same
        let var2 = random_walk_variance(0.0, 50);
        assert!(var2.abs() < 1e-12);
    }

    #[test]
    fn test_zero_steps() {
        assert!(random_walk_mean(0.5, 0).abs() < 1e-12);
        assert!(random_walk_variance(0.5, 0).abs() < 1e-12);
    }

    #[test]
    fn test_variance_linear_in_steps() {
        // Var(2n) = 2·Var(n) for fixed p
        let p = 0.6;
        let v1 = random_walk_variance(p, 50);
        let v2 = random_walk_variance(p, 100);
        assert!((v2 - 2.0 * v1).abs() < 1e-10);
    }
}
