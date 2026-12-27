//! `backpropagation` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_02fcd3fd;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_02fcd3fd<T> = std::result::Result<T, BoundaryError_02fcd3fd>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `backpropagation` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Backpropagation {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Backpropagation {
    /// Construct a finite carrier.
    pub fn new(degree: usize, label: impl Into<String>) -> Self {
        Self {
            degree,
            label: label.into(),
        }
    }

    /// Authority fence (never mints PROVED/GlobalGreen).
    pub fn authority_fence() -> &'static str {
        AUTHORITY_FENCE
    }
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Backpropagation::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Backpropagation::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChainRuleGradients {
    grad_w1: i64,
    grad_w2: i64,
    grad_x: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChainRuleError { Overflow, Identity }

// Origin: code/rust/src/sciences/machine_learning/src/backpropagation.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:backpropagation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ChainRuleError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ChainRuleError {}

impl ChainRuleGradients {
    /// Scalar chain `z2 = w2 * w1 * x` with upstream derivative 1.
    pub fn try_new(x: i64, w1: i64, w2: i64) -> Result<Self, ChainRuleError> {
        let grad_w2 = w1.checked_mul(x).ok_or(ChainRuleError::Overflow)?;
        let grad_w1 = w2.checked_mul(x).ok_or(ChainRuleError::Overflow)?;
        let grad_x = w1.checked_mul(w2).ok_or(ChainRuleError::Overflow)?;
        let z2 = grad_w2.checked_mul(w2).ok_or(ChainRuleError::Overflow)?;
        let again = grad_x.checked_mul(x).ok_or(ChainRuleError::Overflow)?;
        if z2 != again {
            return Err(ChainRuleError::Identity);
        }
        Ok(Self { grad_w1, grad_w2, grad_x })
    }

    pub fn gradients(&self) -> (i64, i64, i64) { (self.grad_w1, self.grad_w2, self.grad_x) }
}

#[cfg(test)]
mod chain_rule_checks {
    use super::*;

    #[test]
    fn upstream_one_splits_across_two_weights() {
        let grads = ChainRuleGradients::try_new(3, 4, 5);
        assert!(matches!(grads, Ok(g) if g.gradients() == (15, 12, 20)));
    }

    #[test]
    fn overflow_is_refused() {
        assert!(matches!(ChainRuleGradients::try_new(i64::MAX, 2, 2), Err(ChainRuleError::Overflow)));
    }
}
