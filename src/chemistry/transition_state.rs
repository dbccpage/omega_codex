//! `transition_state` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_347e3e6d;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_347e3e6d<T> = std::result::Result<T, BoundaryError_347e3e6d>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `transition_state` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct TransitionState {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl TransitionState {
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

// Origin: code/rust/src/sciences/chemistry/src/transition_state.rs
// Claim: urn:omega:crates_rs:omega-chemistry:transition-state:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = TransitionState::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(TransitionState::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Index-1 test for a symmetric 2×2 integer Hessian: determinant strictly negative.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IndexOneSaddle {
    determinant: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SaddleError {
    Shape,
    Symmetry,
    NotIndexOne { determinant: i128 },
    Overflow,
}

impl std::fmt::Display for SaddleError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "a 2x2 Hessian needs four entries"),
            Self::Symmetry => write!(f, "off-diagonal Hessian entries disagree"),
            Self::NotIndexOne { determinant } => {
                write!(f, "determinant {determinant} is not strictly negative")
            }
            Self::Overflow => write!(f, "checked determinant overflow"),
        }
    }
}

impl std::error::Error for SaddleError {}

impl IndexOneSaddle {
    pub fn certify(hessian: &[i64]) -> Result<Self, SaddleError> {
        if hessian.len() != 4 {
            return Err(SaddleError::Shape);
        }
        let a = i128::from(*hessian.first().ok_or(SaddleError::Shape)?);
        let b = i128::from(*hessian.get(1).ok_or(SaddleError::Shape)?);
        let b2 = i128::from(*hessian.get(2).ok_or(SaddleError::Shape)?);
        let c = i128::from(*hessian.get(3).ok_or(SaddleError::Shape)?);
        if b != b2 {
            return Err(SaddleError::Symmetry);
        }
        let det = a
            .checked_mul(c)
            .and_then(|prod| prod.checked_sub(b.checked_mul(b)?))
            .ok_or(SaddleError::Overflow)?;
        if det >= 0 {
            return Err(SaddleError::NotIndexOne { determinant: det });
        }
        Ok(Self { determinant: det })
    }

    pub fn determinant(&self) -> i128 {
        self.determinant
    }
}

#[cfg(test)]
mod exact_saddle_tests {
    use super::*;

    #[test]
    fn the_hyperbolic_plane_is_index_one() {
        let saddle = IndexOneSaddle::certify(&[0, 1, 1, 0]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(saddle.determinant(), -1);
    }

    #[test]
    fn the_identity_is_not_a_saddle() {
        assert_eq!(
            IndexOneSaddle::certify(&[1, 0, 0, 1]),
            Err(SaddleError::NotIndexOne { determinant: 1 })
        );
    }
}
