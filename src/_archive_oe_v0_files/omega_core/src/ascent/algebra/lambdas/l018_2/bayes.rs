//! # L018_2 — Bayesian Inference
//! status: Coal
//! invariance_level: Tier 1
//! logic_system: Conditional Probability
//! substrate: Rust
//!
//! Extracted from L018 to maintain primitive purity.
//! Operations applying Bayes' theorem and total probability.

/// Bayes' theorem: P(A|B) = P(B|A)·P(A) / P(B).
pub fn bayes(prior: f64, likelihood: f64, evidence: f64) -> f64 {
    prior * likelihood / evidence
}

/// Total probability: P(B) = Σ P(B|Aᵢ)·P(Aᵢ).
pub fn total_probability(conditionals: &[f64], priors: &[f64]) -> f64 {
    conditionals.iter().zip(priors).map(|(c, p)| c * p).sum()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_bayes_basic() {
        // P(A) = 0.01, P(B|A) = 0.9, P(B) = 0.1 → P(A|B) = 0.09
        let posterior = bayes(0.01, 0.9, 0.1);
        assert!((posterior - 0.09).abs() < 1e-12);
    }

    #[test]
    fn test_bayes_certain_evidence() {
        // P(B|A) = 1, P(A) = 0.5, P(B) = 0.5 → P(A|B) = 1
        let posterior = bayes(0.5, 1.0, 0.5);
        assert!((posterior - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_bayes_uniform_prior() {
        // Uniform prior: P(A|B) = P(B|A) / P(B) * P(A)
        let prior = 0.5;
        let likelihood = 0.8;
        let evidence = 0.6;
        let posterior = bayes(prior, likelihood, evidence);
        assert!((posterior - prior * likelihood / evidence).abs() < 1e-12);
    }

    #[test]
    fn test_total_probability_partition() {
        // Two-partition: P(B) = P(B|A)P(A) + P(B|¬A)P(¬A)
        let conditionals = vec![0.9, 0.2];
        let priors = vec![0.3, 0.7];
        let p_b = total_probability(&conditionals, &priors);
        assert!((p_b - (0.9 * 0.3 + 0.2 * 0.7)).abs() < 1e-12);
    }

    #[test]
    fn test_total_probability_certain() {
        // If P(B|Aᵢ) = 1 for all i, then P(B) = Σ P(Aᵢ) = 1
        let conditionals = vec![1.0, 1.0, 1.0];
        let priors = vec![0.2, 0.3, 0.5];
        let p_b = total_probability(&conditionals, &priors);
        assert!((p_b - 1.0).abs() < 1e-12);
    }

    #[test]
    fn test_bayes_total_probability_roundtrip() {
        // Bayes + total probability consistency:
        // P(A₁|B) = P(B|A₁)P(A₁) / P(B) where P(B) from total_probability
        let priors = vec![0.3, 0.7];
        let likelihoods = vec![0.9, 0.2];
        let p_b = total_probability(&likelihoods, &priors);
        let posterior = bayes(priors[0], likelihoods[0], p_b);
        // Sum of all posteriors must equal 1
        let posterior_2 = bayes(priors[1], likelihoods[1], p_b);
        assert!((posterior + posterior_2 - 1.0).abs() < 1e-12);
    }
}
