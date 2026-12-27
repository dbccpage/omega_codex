//! `attention_head` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_f8681129;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_f8681129<T> = std::result::Result<T, BoundaryError_f8681129>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `attention_head` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct AttentionHead {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl AttentionHead {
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

// Origin: code/rust/src/sciences/machine_learning/src/attention_head.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:attention-head:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = AttentionHead::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(AttentionHead::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact one-hot or uniform-tie attention from integer query-key dots.
///
/// Weights are `(numerator, denominator)` and the numerators sum to the denominator.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExactAttention {
    weights: Vec<(i128, i128)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AttentionError {
    Empty,
    Shape,
    Overflow,
    Mass,
}

impl std::fmt::Display for AttentionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Empty => write!(f, "attention needs a query and at least one key"),
            Self::Shape => write!(f, "every key must match the query dimension"),
            Self::Overflow => write!(f, "checked dot product overflow"),
            Self::Mass => write!(f, "attention weights do not sum to one"),
        }
    }
}

impl std::error::Error for AttentionError {}

fn compute_key_dot(query: &[i64], key: &[i64]) -> Result<i128, AttentionError> {
    if key.len() != query.len() {
        return Err(AttentionError::Shape);
    }
    let mut dot = 0i128;
    for (left, right) in query.iter().zip(key) {
        let term = i128::from(*left)
            .checked_mul(i128::from(*right))
            .ok_or(AttentionError::Overflow)?;
        dot = dot.checked_add(term).ok_or(AttentionError::Overflow)?;
    }
    Ok(dot)
}

fn compute_attention_scores(
    query: &[i64],
    keys: &[Vec<i64>],
) -> Result<Vec<i128>, AttentionError> {
    let mut scores = Vec::with_capacity(keys.len());
    for key in keys {
        scores.push(compute_key_dot(query, key)?);
    }
    Ok(scores)
}

fn verify_attention_mass(weights: &[(i128, i128)], den: i128) -> Result<(), AttentionError> {
    let mut mass = 0i128;
    for (num, _) in weights {
        mass = mass.checked_add(*num).ok_or(AttentionError::Overflow)?;
    }
    if mass != den {
        return Err(AttentionError::Mass);
    }
    Ok(())
}

impl ExactAttention {
    pub fn from_dots(query: &[i64], keys: &[Vec<i64>]) -> Result<Self, AttentionError> {
        if query.is_empty() || keys.is_empty() {
            return Err(AttentionError::Empty);
        }
        let scores = compute_attention_scores(query, keys)?;
        let max = scores.iter().copied().max().ok_or(AttentionError::Empty)?;
        let ties = scores.iter().filter(|score| **score == max).count();
        let den = i128::try_from(ties).map_err(|_| AttentionError::Overflow)?;
        if den <= 0 {
            return Err(AttentionError::Mass);
        }
        let weights: Vec<(i128, i128)> = scores
            .iter()
            .map(|score| if *score == max { (1, den) } else { (0, den) })
            .collect();
        verify_attention_mass(&weights, den)?;
        Ok(Self { weights })
    }

    pub fn weights(&self) -> &[(i128, i128)] {
        &self.weights
    }
}

#[cfg(test)]
mod exact_attention_tests {
    use super::*;

    #[test]
    fn a_unique_maximum_is_one_hot() {
        let head = ExactAttention::from_dots(&[1, 0], &[vec![1, 0], vec![0, 1]]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(head.weights(), &[(1, 1), (0, 1)]);
    }

    #[test]
    fn a_tie_splits_the_mass_evenly() {
        let head = ExactAttention::from_dots(&[1, 0], &[vec![1, 0], vec![1, 0]]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(head.weights(), &[(1, 2), (1, 2)]);
    }
}
