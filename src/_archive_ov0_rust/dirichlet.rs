//! --- yaml
//! title: dirichlet
//! file_name: dirichlet.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/dirichlet.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Dirichlet Parameter Learning — The Memory Engine
//
// When a Majorana transformation T reduces the magic gap, we want the system
// to *remember* that T works well on this class of problem. Currently the
// system retries blindly. This engine gives it convergent intuition.
//
// Mechanism: Dirichlet-Categorical conjugate updating.
//
// 1. Prior: Each transform type T_i has pseudo-counts α_i (initially uniform).
// 2. The probability of selecting T_i ~ Dir(α).
// 3. After observing that T_i reduced the gap by δ:
//      α_i += η * f(δ)    (Hebbian update: "what worked, do more")
// 4. The posterior Dir(α') immediately gives a better sampling distribution.
//
// This is exact Bayesian updating — no gradient descent, no loss functions,
// no backpropagation. The Dirichlet-Categorical conjugacy means the posterior
// is analytically available after each observation.
//
// Connection to Active Inference: The Dirichlet parameters are the "D" matrix
// in the generative model. EFE (efe.rs) uses these to compute Q(s_τ | π).
//
// Source: Da Costa et al. (2020), Friston et al. (2017) "Active Inference:
//         A Process Theory"

use std::fmt;

// ============================================================================
// Core: Dirichlet distribution over transform types
// ============================================================================

/// A Dirichlet distribution parameterized by concentration (pseudo-count) vector α.
///
/// Each α_i represents accumulated evidence for transform type i.
/// The expected probability of selecting type i is α_i / Σα.
#[derive(Clone, Debug)]
pub struct DirichletPrior {
    /// Pseudo-counts (concentration parameters). All must be > 0.
    pub alpha: Vec<f64>,
    /// Human-readable labels for each category.
    pub labels: Vec<String>,
    /// Learning rate: scales the update magnitude.
    pub learning_rate: f64,
    /// Decay factor: applied each round to prevent runaway concentration.
    /// α_i = max(α_min, α_i * decay) before update.
    pub decay: f64,
    /// Minimum pseudo-count (prevents any transform from being completely forgotten).
    pub alpha_min: f64,
    /// Total number of updates applied.
    pub n_updates: u64,
}

impl DirichletPrior {
    /// Create a new uniform Dirichlet prior over n categories.
    pub fn uniform(labels: Vec<String>, initial_count: f64) -> Result<Self, DirichletError> {
        if labels.is_empty() {
            return Err(DirichletError::EmptyCategories);
        }
        if initial_count <= 0.0 {
            return Err(DirichletError::InvalidAlpha(initial_count));
        }
        let n = labels.len();
        Ok(DirichletPrior {
            alpha: vec![initial_count; n],
            labels,
            learning_rate: 1.0,
            decay: 0.999,
            alpha_min: 0.1,
            n_updates: 0,
        })
    }

    /// Create with explicit alpha values.
    pub fn with_alpha(
        labels: Vec<String>,
        alpha: Vec<f64>,
        learning_rate: f64,
        decay: f64,
        alpha_min: f64,
    ) -> Result<Self, DirichletError> {
        if labels.len() != alpha.len() {
            return Err(DirichletError::DimensionMismatch {
                expected: labels.len(),
                got: alpha.len(),
            });
        }
        if labels.is_empty() {
            return Err(DirichletError::EmptyCategories);
        }
        for &a in &alpha {
            if a <= 0.0 {
                return Err(DirichletError::InvalidAlpha(a));
            }
        }
        Ok(DirichletPrior {
            alpha,
            labels,
            learning_rate,
            decay,
            alpha_min,
            n_updates: 0,
        })
    }

    /// Number of categories.
    pub fn n_categories(&self) -> usize {
        self.alpha.len()
    }

    /// Total concentration: Σα.
    pub fn total_concentration(&self) -> f64 {
        self.alpha.iter().sum()
    }

    /// Expected probability of each category: E[θ_i] = α_i / Σα.
    pub fn expected_probs(&self) -> Vec<f64> {
        let total = self.total_concentration();
        self.alpha.iter().map(|&a| a / total).collect()
    }

    /// Variance of each category: Var[θ_i] = α_i(Σα - α_i) / (Σα² (Σα + 1)).
    pub fn variance(&self) -> Vec<f64> {
        let total = self.total_concentration();
        let denom = total * total * (total + 1.0);
        self.alpha.iter().map(|&a| a * (total - a) / denom).collect()
    }

    /// Confidence: how concentrated is the distribution?
    /// High concentration = high confidence in the expected probabilities.
    /// Returns total concentration / n_categories (1.0 = uniform prior, higher = more confident).
    pub fn confidence(&self) -> f64 {
        self.total_concentration() / self.n_categories() as f64
    }

    /// Mode of the Dirichlet (only defined when all α_i > 1).
    /// Mode[θ_i] = (α_i - 1) / (Σα - n).
    pub fn mode(&self) -> Option<Vec<f64>> {
        let n = self.n_categories() as f64;
        let total = self.total_concentration();
        if self.alpha.iter().any(|&a| a <= 1.0) || total <= n {
            return None;
        }
        let denom = total - n;
        Some(self.alpha.iter().map(|&a| (a - 1.0) / denom).collect())
    }

    // ========================================================================
    // Updates
    // ========================================================================

    /// Apply decay to all pseudo-counts.
    /// Prevents runaway concentration from early lucky observations.
    fn apply_decay(&mut self) {
        for a in self.alpha.iter_mut() {
            *a = (*a * self.decay).max(self.alpha_min);
        }
    }

    /// Hebbian update: reward transform `idx` based on observed gap reduction `delta`.
    ///
    /// delta > 0 means the gap was reduced (good).
    /// delta <= 0 means the gap increased or stayed the same (no reward).
    ///
    /// Update: α_i += η * f(δ) where f(δ) = δ.clamp(0, δ_max)
    pub fn update_hebbian(
        &mut self,
        idx: usize,
        delta: f64,
        delta_max: f64,
    ) -> Result<UpdateResult, DirichletError> {
        if idx >= self.n_categories() {
            return Err(DirichletError::IndexOutOfBounds {
                idx,
                n: self.n_categories(),
            });
        }

        // Apply decay first
        self.apply_decay();

        let reward = delta.clamp(0.0, delta_max);
        let increment = self.learning_rate * reward;
        let old_alpha = self.alpha[idx];
        self.alpha[idx] += increment;
        self.n_updates += 1;

        Ok(UpdateResult {
            category: self.labels[idx].clone(),
            old_alpha,
            new_alpha: self.alpha[idx],
            increment,
            reward,
            total_concentration: self.total_concentration(),
            n_updates: self.n_updates,
        })
    }

    /// Batch update: given a vector of (index, delta) observations.
    pub fn update_batch(
        &mut self,
        observations: &[(usize, f64)],
        delta_max: f64,
    ) -> Result<Vec<UpdateResult>, DirichletError> {
        // Validate all indices first
        for &(idx, _) in observations {
            if idx >= self.n_categories() {
                return Err(DirichletError::IndexOutOfBounds {
                    idx,
                    n: self.n_categories(),
                });
            }
        }

        // Apply decay once
        self.apply_decay();

        let mut results = Vec::with_capacity(observations.len());
        for &(idx, delta) in observations {
            let reward = delta.clamp(0.0, delta_max);
            let increment = self.learning_rate * reward;
            let old_alpha = self.alpha[idx];
            self.alpha[idx] += increment;
            self.n_updates += 1;

            results.push(UpdateResult {
                category: self.labels[idx].clone(),
                old_alpha,
                new_alpha: self.alpha[idx],
                increment,
                reward,
                total_concentration: self.total_concentration(),
                n_updates: self.n_updates,
            });
        }

        Ok(results)
    }

    /// Anti-Hebbian update: penalize transform `idx` for *increasing* the gap.
    ///
    /// delta < 0 means the gap increased (bad). We reduce α_i.
    /// delta >= 0 means no penalty.
    pub fn update_anti_hebbian(
        &mut self,
        idx: usize,
        delta: f64,
        penalty_rate: f64,
    ) -> Result<UpdateResult, DirichletError> {
        if idx >= self.n_categories() {
            return Err(DirichletError::IndexOutOfBounds {
                idx,
                n: self.n_categories(),
            });
        }

        let penalty = if delta < 0.0 {
            (delta.abs() * penalty_rate).min(self.alpha[idx] - self.alpha_min)
        } else {
            0.0
        };

        let old_alpha = self.alpha[idx];
        self.alpha[idx] = (self.alpha[idx] - penalty).max(self.alpha_min);
        self.n_updates += 1;

        Ok(UpdateResult {
            category: self.labels[idx].clone(),
            old_alpha,
            new_alpha: self.alpha[idx],
            increment: -penalty,
            reward: -delta.min(0.0),
            total_concentration: self.total_concentration(),
            n_updates: self.n_updates,
        })
    }

    /// Select the best transform according to current expected probabilities.
    /// Returns (index, label, probability).
    pub fn best_transform(&self) -> (usize, &str, f64) {
        let probs = self.expected_probs();
        let (idx, &max_p) = probs.iter().enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .unwrap(); // safe: non-empty guaranteed by construction
        (idx, &self.labels[idx], max_p)
    }

    /// Sample an index using Thompson sampling.
    ///
    /// Instead of taking the expected value, we sample from the Dirichlet
    /// and pick the category with the highest sampled probability.
    /// This balances exploitation (high α) with exploration (uncertainty).
    ///
    /// Uses a simple Gamma-based Dirichlet sampler with a basic LCG PRNG.
    pub fn thompson_sample(&self, seed: u64) -> usize {
        let mut rng = seed;
        let mut samples: Vec<f64> = Vec::with_capacity(self.n_categories());

        for &alpha_i in &self.alpha {
            // Sample from Gamma(α_i, 1) using Marsaglia-Tsang method (simplified)
            let g = gamma_sample(alpha_i, &mut rng);
            samples.push(g);
        }

        // Normalize and pick max
        let total: f64 = samples.iter().sum();
        if total <= 1e-15 {
            return 0; // fallback
        }

        samples.iter().enumerate()
            .max_by(|(_, a), (_, b)| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(i, _)| i)
            .unwrap_or(0)
    }

    /// Serialize the prior state for persistence.
    pub fn to_state(&self) -> DirichletState {
        DirichletState {
            alpha: self.alpha.clone(),
            labels: self.labels.clone(),
            learning_rate: self.learning_rate,
            decay: self.decay,
            alpha_min: self.alpha_min,
            n_updates: self.n_updates,
        }
    }

    /// Restore from serialized state.
    pub fn from_state(state: DirichletState) -> Result<Self, DirichletError> {
        DirichletPrior::with_alpha(
            state.labels,
            state.alpha,
            state.learning_rate,
            state.decay,
            state.alpha_min,
        ).map(|mut d| { d.n_updates = state.n_updates; d })
    }
}

// ============================================================================
// Serializable state
// ============================================================================

/// Serializable snapshot of a DirichletPrior.
#[derive(Clone, Debug)]
pub struct DirichletState {
    pub alpha: Vec<f64>,
    pub labels: Vec<String>,
    pub learning_rate: f64,
    pub decay: f64,
    pub alpha_min: f64,
    pub n_updates: u64,
}

// ============================================================================
// Update result
// ============================================================================

#[derive(Clone, Debug)]
pub struct UpdateResult {
    pub category: String,
    pub old_alpha: f64,
    pub new_alpha: f64,
    pub increment: f64,
    pub reward: f64,
    pub total_concentration: f64,
    pub n_updates: u64,
}

// ============================================================================
// Gamma sampling (for Thompson sampling)
// ============================================================================

/// Simple LCG-based PRNG step.
fn lcg_next(state: &mut u64) -> f64 {
    *state = state.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
    // Extract bits for uniform [0, 1)
    ((*state >> 11) as f64) / ((1u64 << 53) as f64)
}

/// Sample from Gamma(alpha, 1) using rejection sampling.
/// For alpha >= 1: Marsaglia-Tsang method.
/// For alpha < 1: boost method (sample Gamma(alpha+1, 1) and scale).
fn gamma_sample(alpha: f64, rng: &mut u64) -> f64 {
    if alpha < 1.0 {
        // Boost: Gamma(a) = Gamma(a+1) * U^(1/a)
        let g = gamma_sample(alpha + 1.0, rng);
        let u = lcg_next(rng);
        return g * u.powf(1.0 / alpha);
    }

    // Marsaglia-Tsang for alpha >= 1
    let d = alpha - 1.0 / 3.0;
    let c = 1.0 / (9.0 * d).sqrt();

    loop {
        let x = standard_normal(rng);
        let v_base = 1.0 + c * x;
        if v_base <= 0.0 { continue; }
        let v = v_base * v_base * v_base;
        let u = lcg_next(rng);
        let x2 = x * x;

        if u < 1.0 - 0.0331 * x2 * x2 {
            return d * v;
        }
        if u.ln() < 0.5 * x2 + d * (1.0 - v + v.ln()) {
            return d * v;
        }
    }
}

/// Box-Muller transform for standard normal samples.
fn standard_normal(rng: &mut u64) -> f64 {
    let u1 = lcg_next(rng).max(1e-15);
    let u2 = lcg_next(rng);
    (-2.0 * u1.ln()).sqrt() * (2.0 * std::f64::consts::PI * u2).cos()
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
pub enum DirichletError {
    EmptyCategories,
    InvalidAlpha(f64),
    IndexOutOfBounds { idx: usize, n: usize },
    DimensionMismatch { expected: usize, got: usize },
}

impl fmt::Display for DirichletError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            DirichletError::EmptyCategories => write!(f, "no categories provided"),
            DirichletError::InvalidAlpha(a) => write!(f, "invalid alpha value: {} (must be > 0)", a),
            DirichletError::IndexOutOfBounds { idx, n } =>
                write!(f, "category index {} out of bounds (n={})", idx, n),
            DirichletError::DimensionMismatch { expected, got } =>
                write!(f, "dimension mismatch: expected {}, got {}", expected, got),
        }
    }
}

impl std::error::Error for DirichletError {}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn majorana_labels() -> Vec<String> {
        vec![
            "Jordan-Wigner".into(),
            "Bravyi-Kitaev".into(),
            "Parity".into(),
            "Ternary-Tree".into(),
        ]
    }

    #[test]
    fn test_uniform_prior_gives_equal_probs() {
        let prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let probs = prior.expected_probs();
        for p in &probs {
            assert!((p - 0.25).abs() < 1e-10, "uniform prior should give 0.25, got {}", p);
        }
    }

    #[test]
    fn test_hebbian_update_increases_alpha() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let result = prior.update_hebbian(0, 0.5, 1.0).unwrap();

        assert!(result.new_alpha > result.old_alpha,
            "Hebbian update should increase alpha");
        assert!(result.increment > 0.0);

        // JW should now be preferred
        let (best_idx, best_label, _) = prior.best_transform();
        assert_eq!(best_idx, 0);
        assert_eq!(best_label, "Jordan-Wigner");
    }

    #[test]
    fn test_no_reward_for_negative_delta() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let result = prior.update_hebbian(1, -0.3, 1.0).unwrap();

        // Negative delta should give zero reward (but decay still applies)
        assert!((result.reward - 0.0).abs() < 1e-10);
        assert!((result.increment - 0.0).abs() < 1e-10);
    }

    #[test]
    fn test_anti_hebbian_penalizes() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 2.0).unwrap();
        let result = prior.update_anti_hebbian(2, -0.5, 0.5).unwrap();

        assert!(result.new_alpha < result.old_alpha,
            "anti-Hebbian should decrease alpha for negative delta");
    }

    #[test]
    fn test_decay_prevents_runaway() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();

        // Apply 1000 updates to JW only
        for _ in 0..1000 {
            prior.update_hebbian(0, 1.0, 1.0).unwrap();
        }

        // JW should be strongly preferred but other alphas should not be zero
        for (i, &a) in prior.alpha.iter().enumerate() {
            assert!(a >= prior.alpha_min,
                "alpha[{}] = {} should be >= alpha_min {}", i, a, prior.alpha_min);
        }
    }

    #[test]
    fn test_convergence_with_consistent_signal() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();

        // Consistently reward BK (index 1)
        for _ in 0..100 {
            prior.update_hebbian(1, 0.3, 1.0).unwrap();
        }

        let probs = prior.expected_probs();
        let bk_prob = probs[1];
        assert!(bk_prob > 0.5,
            "after 100 consistent rewards, BK should have >50% probability, got {:.2}%",
            bk_prob * 100.0);
    }

    #[test]
    fn test_thompson_sampling_explores() {
        let prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();

        // With uniform prior and different seeds, should explore different categories
        let mut selections = [0u32; 4];
        for seed in 0..100u64 {
            let idx = prior.thompson_sample(seed * 7 + 13);
            selections[idx] += 1;
        }

        // Each should be selected at least once (with high probability)
        for (i, &count) in selections.iter().enumerate() {
            assert!(count > 0,
                "category {} was never selected by Thompson sampling in 100 trials", i);
        }
    }

    #[test]
    fn test_batch_update() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let observations = vec![
            (0, 0.5),  // JW worked a bit
            (1, 0.8),  // BK worked better
            (0, 0.3),  // JW worked a bit again
        ];

        let results = prior.update_batch(&observations, 1.0).unwrap();
        assert_eq!(results.len(), 3);

        // BK should have highest alpha (one big reward vs two small ones for JW)
        // but JW had two updates... let's just check both increased
        let probs = prior.expected_probs();
        assert!(probs[0] > probs[2], "JW should be preferred over Parity");
        assert!(probs[1] > probs[2], "BK should be preferred over Parity");
    }

    #[test]
    fn test_serialization_roundtrip() {
        let mut prior = DirichletPrior::uniform(majorana_labels(), 2.0).unwrap();
        prior.update_hebbian(0, 0.5, 1.0).unwrap();
        prior.update_hebbian(1, 0.3, 1.0).unwrap();

        let state = prior.to_state();
        let restored = DirichletPrior::from_state(state).unwrap();

        assert_eq!(prior.alpha, restored.alpha);
        assert_eq!(prior.labels, restored.labels);
        assert_eq!(prior.n_updates, restored.n_updates);
    }

    #[test]
    fn test_variance_decreases_with_evidence() {
        let prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let var_before = prior.variance();

        let mut updated = prior.clone();
        for _ in 0..50 {
            updated.update_hebbian(0, 0.5, 1.0).unwrap();
        }
        let var_after = updated.variance();

        // Total variance should decrease as concentration increases
        let total_var_before: f64 = var_before.iter().sum();
        let total_var_after: f64 = var_after.iter().sum();
        assert!(total_var_after < total_var_before,
            "variance should decrease with evidence: {} -> {}", total_var_before, total_var_after);
    }

    #[test]
    fn test_confidence_increases_with_evidence() {
        let prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        let conf_before = prior.confidence();

        let mut updated = prior.clone();
        for _ in 0..50 {
            updated.update_hebbian(0, 0.5, 1.0).unwrap();
        }
        let conf_after = updated.confidence();

        assert!(conf_after > conf_before,
            "confidence should increase: {} -> {}", conf_before, conf_after);
    }

    #[test]
    fn test_error_cases() {
        assert!(DirichletPrior::uniform(vec![], 1.0).is_err());
        assert!(DirichletPrior::uniform(majorana_labels(), -1.0).is_err());
        assert!(DirichletPrior::uniform(majorana_labels(), 0.0).is_err());

        let mut prior = DirichletPrior::uniform(majorana_labels(), 1.0).unwrap();
        assert!(prior.update_hebbian(99, 0.5, 1.0).is_err());
    }
}
