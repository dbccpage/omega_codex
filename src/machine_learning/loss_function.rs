//! `loss_function` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_9836152b;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_9836152b<T> = std::result::Result<T, BoundaryError_9836152b>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `loss_function` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct LossFunction {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl LossFunction {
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
        let x = LossFunction::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(LossFunction::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/machine_learning/src/loss_function.rs
// Claim: urn:omega:ml:loss:parallelogram:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParallelogramLoss {
    width: usize,
    squared_left: i64,
    squared_right: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ParallelogramLossError {
    EmptyLabel,
    EmptyVector,
    DegreeMismatch { degree: usize, width: usize },
    Overflow { index: usize },
    ClaimMismatch { computed: i64, claimed: i64 },
    IdentityMismatch { left: i64, right: i64 },
}

// Origin: code/rust/src/sciences/machine_learning/src/loss_function.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:loss-function:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ParallelogramLossError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ParallelogramLossError {}

fn squared_norm(values: &[i64]) -> Result<i64, ParallelogramLossError> {
    let mut total = 0i64;
    for (index, value) in values.iter().enumerate() {
        let square = value
            .checked_mul(*value)
            .ok_or(ParallelogramLossError::Overflow { index })?;
        total = total
            .checked_add(square)
            .ok_or(ParallelogramLossError::Overflow { index })?;
    }
    Ok(total)
}

fn sum_and_diff_vectors(
    left: &[i64],
    right: &[i64],
) -> Result<(Vec<i64>, Vec<i64>), ParallelogramLossError> {
    let mut plus = Vec::with_capacity(left.len());
    let mut minus = Vec::with_capacity(left.len());
    for (index, (&x, &y)) in left.iter().zip(right.iter()).enumerate() {
        plus.push(x.checked_add(y).ok_or(ParallelogramLossError::Overflow { index })?);
        minus.push(x.checked_sub(y).ok_or(ParallelogramLossError::Overflow { index })?);
    }
    Ok((plus, minus))
}

fn compute_parallelogram_sides(
    left: &[i64],
    right: &[i64],
) -> Result<(i64, i64), ParallelogramLossError> {
    let (plus, minus) = sum_and_diff_vectors(left, right)?;
    let plus_sq = squared_norm(&plus)?;
    let minus_sq = squared_norm(&minus)?;
    let squared_left = plus_sq
        .checked_add(minus_sq)
        .ok_or(ParallelogramLossError::Overflow { index: 0 })?;
    let x_sq = squared_norm(left)?;
    let y_sq = squared_norm(right)?;
    let two_x = x_sq.checked_mul(2).ok_or(ParallelogramLossError::Overflow { index: 0 })?;
    let two_y = y_sq.checked_mul(2).ok_or(ParallelogramLossError::Overflow { index: 0 })?;
    let squared_right = two_x
        .checked_add(two_y)
        .ok_or(ParallelogramLossError::Overflow { index: 0 })?;
    Ok((squared_left, squared_right))
}

impl ParallelogramLoss {
    pub fn try_from_carrier(
        carrier: &LossFunction,
        left: &[i64],
        right: &[i64],
        claimed_identity: i64,
    ) -> Result<Self, ParallelogramLossError> {
        if carrier.label.is_empty() {
            return Err(ParallelogramLossError::EmptyLabel);
        }
        if left.is_empty() {
            return Err(ParallelogramLossError::EmptyVector);
        }
        if left.len() != carrier.degree || right.len() != carrier.degree {
            return Err(ParallelogramLossError::DegreeMismatch {
                degree: carrier.degree,
                width: left.len(),
            });
        }
        let (squared_left, squared_right) = compute_parallelogram_sides(left, right)?;
        if squared_left != squared_right {
            return Err(ParallelogramLossError::IdentityMismatch {
                left: squared_left,
                right: squared_right,
            });
        }
        if squared_left != claimed_identity {
            return Err(ParallelogramLossError::ClaimMismatch {
                computed: squared_left,
                claimed: claimed_identity,
            });
        }
        Ok(Self {
            width: left.len(),
            squared_left,
            squared_right,
        })
    }

    pub fn width(&self) -> usize {
        self.width
    }

    pub fn squared_left(&self) -> i64 {
        self.squared_left
    }
}

#[cfg(test)]
mod parallelogram_loss_tests {
    use super::*;

    #[test]
    fn parallelogram_holds_for_two_integer_vectors() {
        let carrier = LossFunction::new(2, "sq");
        let witness = ParallelogramLoss::try_from_carrier(&carrier, &[1, 2], &[3, -1], 30);
        assert!(matches!(witness, Ok(ref w) if w.width() == 2 && w.squared_left() == 30));
    }

    #[test]
    fn refuses_a_wrong_identity_claim() {
        let carrier = LossFunction::new(2, "sq");
        let wrong = ParallelogramLoss::try_from_carrier(&carrier, &[1, 2], &[3, -1], 29);
        assert!(matches!(
            wrong,
            Err(ParallelogramLossError::ClaimMismatch { computed: 30, claimed: 29 })
        ));
    }
}
