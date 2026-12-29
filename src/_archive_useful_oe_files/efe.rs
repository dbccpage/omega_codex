//! --- yaml
//! title: efe
//! file_name: efe.rs
//! file_location: ~/anomalon/anomalon_kernel/omega_core/src/engines/efe.rs
//! status: Goo
//! invariance_level: Tier 0
//! logic_system: Subobject Classifier (Ω)
//! substrate: Rust
//! ---

// Expected Free Energy (Ω013b) — The Prudence Engine
//
// VFE (thermodynamic_gate.rs) measures *current* belief quality.
// EFE measures *future* free energy under a policy π.
//
//   G(π) = Risk + Ambiguity
//
// where:
//   Risk     = D_KL[ Q(s_τ | π) || P(s_τ) ]
//              "How far will this policy take us from our preferred states?"
//
//   Ambiguity = E_Q[ H[ P(o_τ | s_τ) ] ]
//               "How uncertain are the observations we'll get?"
//
// A policy with *low* G(π) is preferred: it leads to states we want (low risk)
// and states we can observe clearly (low ambiguity).
//
// Application to the sign problem: before trying a Majorana transformation T
// on a subspace, compute G(T). If G(T) >> 0, T is likely to waste compute
// without reducing the magic gap. The Black Rod kills it.
//
// Source: Friston (2015) "Active Inference and Epistemic Value",
//         Da Costa et al. (2020) "Active inference on discrete state-spaces"
//
// Ref: Meta-21 (Omniversal Knowledge Reactor) — this is the cost function
// that gives the Reactor "prudence".

use std::fmt;

// ============================================================================
// Core types
// ============================================================================

/// A discrete probability distribution, row-major.
/// Invariant: entries sum to 1.0 (within tolerance).
#[derive(Clone, Debug)]
pub struct Categorical {
    pub probs: Vec<f64>,
}

impl Categorical {
    /// Create a new categorical distribution, normalizing if needed.
    pub fn new(probs: Vec<f64>) -> Result<Self, EFEError> {
        if probs.is_empty() {
            return Err(EFEError::EmptyDistribution);
        }
        let sum: f64 = probs.iter().sum();
        if sum <= 1e-15 {
            return Err(EFEError::ZeroMass);
        }
        let normalized: Vec<f64> = probs.iter().map(|p| p / sum).collect();
        Ok(Categorical { probs: normalized })
    }

    /// Uniform distribution over n states.
    pub fn uniform(n: usize) -> Result<Self, EFEError> {
        if n == 0 {
            return Err(EFEError::EmptyDistribution);
        }
        Ok(Categorical { probs: vec![1.0 / n as f64; n] })
    }

    pub fn len(&self) -> usize {
        self.probs.len()
    }

    pub fn is_empty(&self) -> bool {
        self.probs.is_empty()
    }

    /// Shannon entropy H[P] = -Σ p ln p
    pub fn entropy(&self) -> f64 {
        self.probs.iter()
            .filter(|&&p| p > 1e-15)
            .map(|&p| -p * p.ln())
            .sum()
    }
}

/// Likelihood matrix A: P(o | s).
///
/// Row i = distribution over observations given hidden state i.
/// Shape: n_states × n_observations.
#[derive(Clone, Debug)]
pub struct LikelihoodMatrix {
    pub rows: Vec<Vec<f64>>,
    pub n_states: usize,
    pub n_obs: usize,
}

impl LikelihoodMatrix {
    pub fn new(rows: Vec<Vec<f64>>) -> Result<Self, EFEError> {
        if rows.is_empty() {
            return Err(EFEError::EmptyDistribution);
        }
        let n_obs = rows[0].len();
        if n_obs == 0 {
            return Err(EFEError::EmptyDistribution);
        }
        for (i, row) in rows.iter().enumerate() {
            if row.len() != n_obs {
                return Err(EFEError::DimensionMismatch {
                    expected: n_obs,
                    got: row.len(),
                    context: format!("row {}", i),
                });
            }
        }
        Ok(LikelihoodMatrix {
            n_states: rows.len(),
            n_obs,
            rows,
        })
    }

    /// Identity likelihood: each state maps deterministically to one observation.
    pub fn identity(n: usize) -> Result<Self, EFEError> {
        if n == 0 {
            return Err(EFEError::EmptyDistribution);
        }
        let rows: Vec<Vec<f64>> = (0..n).map(|i| {
            let mut row = vec![0.0; n];
            row[i] = 1.0;
            row
        }).collect();
        LikelihoodMatrix::new(rows)
    }

    /// Entropy of the observation distribution for a given state.
    /// H[ P(o | s_i) ] = -Σ_o A[i][o] ln A[i][o]
    fn observation_entropy(&self, state_idx: usize) -> f64 {
        self.rows[state_idx].iter()
            .filter(|&&p| p > 1e-15)
            .map(|&p| -p * p.ln())
            .sum()
    }
}

/// Transition matrix B(π): P(s_τ | s_{τ-1}, π).
///
/// For a given policy π, this is a stochastic matrix.
/// Row i = distribution over next states given current state i under π.
#[derive(Clone, Debug)]
pub struct TransitionMatrix {
    pub rows: Vec<Vec<f64>>,
    pub n_states: usize,
}

impl TransitionMatrix {
    pub fn new(rows: Vec<Vec<f64>>) -> Result<Self, EFEError> {
        if rows.is_empty() {
            return Err(EFEError::EmptyDistribution);
        }
        let n = rows.len();
        for (i, row) in rows.iter().enumerate() {
            if row.len() != n {
                return Err(EFEError::DimensionMismatch {
                    expected: n,
                    got: row.len(),
                    context: format!("transition row {}", i),
                });
            }
        }
        Ok(TransitionMatrix { n_states: n, rows })
    }

    /// Identity transition: states don't change.
    pub fn identity(n: usize) -> Result<Self, EFEError> {
        if n == 0 {
            return Err(EFEError::EmptyDistribution);
        }
        let rows: Vec<Vec<f64>> = (0..n).map(|i| {
            let mut row = vec![0.0; n];
            row[i] = 1.0;
            row
        }).collect();
        TransitionMatrix::new(rows)
    }

    /// Apply transition: given Q(s_t), compute Q(s_{t+1} | π) = B^T Q(s_t).
    pub fn propagate(&self, belief: &Categorical) -> Result<Categorical, EFEError> {
        if belief.len() != self.n_states {
            return Err(EFEError::DimensionMismatch {
                expected: self.n_states,
                got: belief.len(),
                context: "belief propagation".into(),
            });
        }

        let mut next = vec![0.0; self.n_states];
        for j in 0..self.n_states {
            for i in 0..self.n_states {
                next[j] += self.rows[i][j] * belief.probs[i];
            }
        }
        Categorical::new(next)
    }
}

// ============================================================================
// Policy representation
// ============================================================================

/// A policy is a sequence of actions (here represented as transition matrices).
/// For single-step EFE, it's just one transition matrix.
#[derive(Clone, Debug)]
pub struct Policy {
    /// Human-readable name (e.g., "Majorana-JW" or "Majorana-BK")
    pub name: String,
    /// The transition matrix under this policy
    pub transition: TransitionMatrix,
}

// ============================================================================
// Expected Free Energy computation
// ============================================================================

/// Result of EFE evaluation for a single policy.
#[derive(Clone, Debug)]
pub struct EFEResult {
    /// Policy name
    pub policy_name: String,
    /// G(π) = Risk + Ambiguity
    pub g: f64,
    /// Risk: D_KL[ Q(s_τ | π) || P(s_τ) ]
    pub risk: f64,
    /// Ambiguity: E_Q[ H[ P(o_τ | s_τ) ] ]
    pub ambiguity: f64,
    /// Predicted belief after applying policy
    pub predicted_belief: Vec<f64>,
}

/// Evaluate EFE for a set of policies and rank them.
#[derive(Clone, Debug)]
pub struct EFERanking {
    pub results: Vec<EFEResult>,
    /// Index of the best (lowest G) policy
    pub best_idx: usize,
    /// G value of the best policy
    pub best_g: f64,
}

/// The EFE engine.
pub struct ExpectedFreeEnergy {
    /// Likelihood matrix A: P(o | s)
    pub likelihood: LikelihoodMatrix,
    /// Prior preference over states P(s_τ) — "where we want to be"
    pub preferred_states: Categorical,
    /// Current belief Q(s_t)
    pub current_belief: Categorical,
}

impl ExpectedFreeEnergy {
    pub fn new(
        likelihood: LikelihoodMatrix,
        preferred_states: Categorical,
        current_belief: Categorical,
    ) -> Result<Self, EFEError> {
        let n = likelihood.n_states;
        if preferred_states.len() != n {
            return Err(EFEError::DimensionMismatch {
                expected: n,
                got: preferred_states.len(),
                context: "preferred_states vs likelihood".into(),
            });
        }
        if current_belief.len() != n {
            return Err(EFEError::DimensionMismatch {
                expected: n,
                got: current_belief.len(),
                context: "current_belief vs likelihood".into(),
            });
        }
        Ok(ExpectedFreeEnergy {
            likelihood,
            preferred_states,
            current_belief,
        })
    }

    /// Compute G(π) for a single policy.
    ///
    /// G(π) = Risk + Ambiguity
    ///
    /// Risk     = D_KL[ Q(s_τ | π) || P(s_τ) ]
    /// Ambiguity = E_{Q(s_τ|π)}[ H[ P(o_τ | s_τ) ] ]
    pub fn evaluate_policy(&self, policy: &Policy) -> Result<EFEResult, EFEError> {
        // 1. Propagate belief through transition: Q(s_τ | π) = B^T Q(s_t)
        let predicted = policy.transition.propagate(&self.current_belief)?;

        // 2. Risk = D_KL[ Q(s_τ | π) || P(s_τ) ]
        let risk = kl_divergence(&predicted, &self.preferred_states);

        // 3. Ambiguity = E_{Q(s_τ|π)}[ H[ P(o_τ | s_τ) ] ]
        let ambiguity: f64 = predicted.probs.iter().enumerate()
            .map(|(i, &q_s)| {
                if q_s <= 1e-15 { return 0.0; }
                q_s * self.likelihood.observation_entropy(i)
            })
            .sum();

        let g = risk + ambiguity;

        Ok(EFEResult {
            policy_name: policy.name.clone(),
            g,
            risk,
            ambiguity,
            predicted_belief: predicted.probs,
        })
    }

    /// Evaluate all policies and rank by G(π). Lower is better.
    pub fn rank_policies(&self, policies: &[Policy]) -> Result<EFERanking, EFEError> {
        if policies.is_empty() {
            return Err(EFEError::NoPolicies);
        }

        let mut results: Vec<EFEResult> = Vec::with_capacity(policies.len());
        for policy in policies {
            results.push(self.evaluate_policy(policy)?);
        }

        let (best_idx, best_g) = results.iter().enumerate()
            .min_by(|(_, a), (_, b)| a.g.partial_cmp(&b.g).unwrap_or(std::cmp::Ordering::Equal))
            .map(|(i, r)| (i, r.g))
            .unwrap(); // safe: we checked non-empty

        Ok(EFERanking {
            results,
            best_idx,
            best_g,
        })
    }

    /// Kill gate: should this policy be pruned before execution?
    ///
    /// Returns true if G(π) exceeds the threshold — meaning the policy
    /// is too expensive/risky relative to its expected information gain.
    pub fn should_kill(&self, policy: &Policy, g_threshold: f64) -> Result<bool, EFEError> {
        let result = self.evaluate_policy(policy)?;
        Ok(result.g > g_threshold)
    }
}

// ============================================================================
// KL Divergence
// ============================================================================

/// D_KL[ Q || P ] = Σ Q(s) ln( Q(s) / P(s) )
fn kl_divergence(q: &Categorical, p: &Categorical) -> f64 {
    q.probs.iter().zip(p.probs.iter())
        .map(|(&qi, &pi)| {
            if qi <= 1e-15 { return 0.0; }
            if pi <= 1e-15 { return qi * 20.0; } // Large penalty for support mismatch
            qi * (qi.ln() - pi.ln())
        })
        .sum()
}

// ============================================================================
// Integration with magic_gap: Majorana policy evaluation
// ============================================================================

/// Create a policy from a Majorana transformation's predicted transition.
///
/// Given a transform type (e.g., Jordan-Wigner, Bravyi-Kitaev) and its
/// predicted effect on the state space, build a Policy for EFE evaluation.
pub fn majorana_policy(
    name: &str,
    transition_probs: Vec<Vec<f64>>,
) -> Result<Policy, EFEError> {
    Ok(Policy {
        name: name.to_string(),
        transition: TransitionMatrix::new(transition_probs)?,
    })
}

/// Quick EFE check for a set of Majorana transforms.
///
/// Returns the index and name of the best transform, or None if all
/// exceed the kill threshold.
pub fn best_majorana_transform(
    likelihood: LikelihoodMatrix,
    preferred_states: Categorical,
    current_belief: Categorical,
    transforms: &[Policy],
    kill_threshold: f64,
) -> Result<Option<(usize, String, f64)>, EFEError> {
    let efe = ExpectedFreeEnergy::new(likelihood, preferred_states, current_belief)?;
    let ranking = efe.rank_policies(transforms)?;

    if ranking.best_g > kill_threshold {
        Ok(None) // All policies too expensive
    } else {
        let best = &ranking.results[ranking.best_idx];
        Ok(Some((ranking.best_idx, best.policy_name.clone(), best.g)))
    }
}

// ============================================================================
// Errors
// ============================================================================

#[derive(Clone, Debug, PartialEq)]
pub enum EFEError {
    EmptyDistribution,
    ZeroMass,
    NoPolicies,
    DimensionMismatch {
        expected: usize,
        got: usize,
        context: String,
    },
}

impl fmt::Display for EFEError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            EFEError::EmptyDistribution => write!(f, "empty distribution"),
            EFEError::ZeroMass => write!(f, "distribution has zero total mass"),
            EFEError::NoPolicies => write!(f, "no policies to evaluate"),
            EFEError::DimensionMismatch { expected, got, context } =>
                write!(f, "dimension mismatch in {}: expected {}, got {}", context, expected, got),
        }
    }
}

impl std::error::Error for EFEError {}

// ============================================================================
// Tests
// ============================================================================

#[cfg(test)]
mod tests {
    use super::*;

    fn setup_simple() -> (LikelihoodMatrix, Categorical, Categorical) {
        // 3 states, 3 observations
        // State 0 = "negative magic gap found" (preferred)
        // State 1 = "zero gap"
        // State 2 = "positive gap" (not useful)
        let a = LikelihoodMatrix::new(vec![
            vec![0.9, 0.05, 0.05],  // State 0: clear signal
            vec![0.1, 0.8, 0.1],    // State 1: ambiguous
            vec![0.05, 0.15, 0.8],  // State 2: clear but wrong
        ]).unwrap();

        // We prefer state 0 (negative gap)
        let preferred = Categorical::new(vec![0.8, 0.15, 0.05]).unwrap();

        // Currently uncertain
        let belief = Categorical::uniform(3).unwrap();

        (a, preferred, belief)
    }

    #[test]
    fn test_efe_prefers_policy_toward_preferred_state() {
        let (a, preferred, belief) = setup_simple();
        let efe = ExpectedFreeEnergy::new(a, preferred, belief).unwrap();

        // Policy A: moves toward state 0 (preferred)
        let good_policy = Policy {
            name: "toward_negative_gap".into(),
            transition: TransitionMatrix::new(vec![
                vec![1.0, 0.0, 0.0],
                vec![0.7, 0.2, 0.1],
                vec![0.5, 0.3, 0.2],
            ]).unwrap(),
        };

        // Policy B: moves toward state 2 (not useful)
        let bad_policy = Policy {
            name: "toward_positive_gap".into(),
            transition: TransitionMatrix::new(vec![
                vec![0.2, 0.3, 0.5],
                vec![0.1, 0.2, 0.7],
                vec![0.0, 0.0, 1.0],
            ]).unwrap(),
        };

        let g_good = efe.evaluate_policy(&good_policy).unwrap();
        let g_bad = efe.evaluate_policy(&bad_policy).unwrap();

        assert!(g_good.g < g_bad.g,
            "policy toward preferred state should have lower G: {:.4} vs {:.4}",
            g_good.g, g_bad.g);
    }

    #[test]
    fn test_efe_risk_is_zero_for_preferred_distribution() {
        let (a, preferred, _) = setup_simple();
        let efe = ExpectedFreeEnergy::new(a, preferred.clone(), preferred.clone()).unwrap();

        // Identity policy: stay where you are
        let stay = Policy {
            name: "stay".into(),
            transition: TransitionMatrix::identity(3).unwrap(),
        };

        let result = efe.evaluate_policy(&stay).unwrap();
        assert!(result.risk < 1e-10,
            "risk should be ~0 when belief matches preference: {}", result.risk);
    }

    #[test]
    fn test_ambiguity_zero_for_deterministic_observations() {
        // Identity likelihood: each state gives a unique observation
        let a = LikelihoodMatrix::identity(3).unwrap();
        let preferred = Categorical::uniform(3).unwrap();
        let belief = Categorical::uniform(3).unwrap();

        let efe = ExpectedFreeEnergy::new(a, preferred, belief).unwrap();
        let stay = Policy {
            name: "stay".into(),
            transition: TransitionMatrix::identity(3).unwrap(),
        };

        let result = efe.evaluate_policy(&stay).unwrap();
        assert!(result.ambiguity < 1e-10,
            "ambiguity should be 0 with deterministic observations: {}", result.ambiguity);
    }

    #[test]
    fn test_ranking_selects_best_policy() {
        let (a, preferred, belief) = setup_simple();
        let efe = ExpectedFreeEnergy::new(a, preferred, belief).unwrap();

        let policies = vec![
            Policy {
                name: "bad".into(),
                transition: TransitionMatrix::new(vec![
                    vec![0.1, 0.1, 0.8],
                    vec![0.1, 0.1, 0.8],
                    vec![0.1, 0.1, 0.8],
                ]).unwrap(),
            },
            Policy {
                name: "good".into(),
                transition: TransitionMatrix::new(vec![
                    vec![0.8, 0.1, 0.1],
                    vec![0.8, 0.1, 0.1],
                    vec![0.8, 0.1, 0.1],
                ]).unwrap(),
            },
        ];

        let ranking = efe.rank_policies(&policies).unwrap();
        assert_eq!(ranking.best_idx, 1, "should select 'good' policy");
        assert_eq!(ranking.results[ranking.best_idx].policy_name, "good");
    }

    #[test]
    fn test_kill_gate_prunes_bad_policies() {
        let (a, preferred, belief) = setup_simple();
        let efe = ExpectedFreeEnergy::new(a, preferred, belief).unwrap();

        let terrible_policy = Policy {
            name: "waste_compute".into(),
            transition: TransitionMatrix::new(vec![
                vec![0.0, 0.0, 1.0],
                vec![0.0, 0.0, 1.0],
                vec![0.0, 0.0, 1.0],
            ]).unwrap(),
        };

        // With a very low threshold, this should be killed
        assert!(efe.should_kill(&terrible_policy, 0.01).unwrap(),
            "terrible policy should be killed");
    }

    #[test]
    fn test_kl_divergence_zero_for_identical() {
        let p = Categorical::new(vec![0.3, 0.7]).unwrap();
        let kl = kl_divergence(&p, &p);
        assert!(kl.abs() < 1e-10, "KL(P || P) should be 0, got {}", kl);
    }

    #[test]
    fn test_kl_divergence_positive() {
        let q = Categorical::new(vec![0.9, 0.1]).unwrap();
        let p = Categorical::new(vec![0.5, 0.5]).unwrap();
        let kl = kl_divergence(&q, &p);
        assert!(kl > 0.0, "KL(Q || P) should be positive for Q ≠ P: {}", kl);
    }

    #[test]
    fn test_entropy_uniform_maximizes() {
        let uniform = Categorical::uniform(4).unwrap();
        let peaked = Categorical::new(vec![0.97, 0.01, 0.01, 0.01]).unwrap();
        assert!(uniform.entropy() > peaked.entropy(),
            "uniform should have higher entropy: {} vs {}", uniform.entropy(), peaked.entropy());
    }

    #[test]
    fn test_majorana_policy_helper() {
        let policy = majorana_policy("JW-half-filling", vec![
            vec![0.6, 0.4],
            vec![0.3, 0.7],
        ]).unwrap();
        assert_eq!(policy.name, "JW-half-filling");
        assert_eq!(policy.transition.n_states, 2);
    }
}
