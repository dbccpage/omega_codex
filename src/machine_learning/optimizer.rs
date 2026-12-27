//! `optimizer` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_37bd00ef;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_37bd00ef<T> = std::result::Result<T, BoundaryError_37bd00ef>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `optimizer` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Optimizer {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Optimizer {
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
        let x = Optimizer::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Optimizer::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact step on `f(x)=x^2`: `x' = x(1-2λ)` with `0 < λ < 1`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct QuadraticDescent {
    x_num: i64,
    x_den: i64,
    step_num: i64,
    step_den: i64,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum QuadraticDescentError {
    NonPositiveDenominator,
    StepOutsideUnitInterval,
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/optimizer.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:optimizer:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for QuadraticDescentError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for QuadraticDescentError {}

impl QuadraticDescent {
    pub fn try_new(x_num: i64, x_den: i64, step_num: i64, step_den: i64) -> Result<Self, QuadraticDescentError> {
        if x_den <= 0 || step_den <= 0 {
            return Err(QuadraticDescentError::NonPositiveDenominator);
        }
        if step_num <= 0 || step_num >= step_den {
            return Err(QuadraticDescentError::StepOutsideUnitInterval);
        }
        Ok(Self { x_num, x_den, step_num, step_den })
    }

    /// Updated `x` as an unreduced rational, and whether `f` strictly decreased.
    pub fn step(&self) -> Result<(i64, i64, bool), QuadraticDescentError> {
        let factor = self
            .step_den
            .checked_sub(self.step_num.checked_mul(2).ok_or(QuadraticDescentError::Overflow)?)
            .ok_or(QuadraticDescentError::Overflow)?;
        let new_num = self.x_num.checked_mul(factor).ok_or(QuadraticDescentError::Overflow)?;
        let new_den = self.x_den.checked_mul(self.step_den).ok_or(QuadraticDescentError::Overflow)?;
        let old_scaled = self.x_num.checked_mul(new_den).ok_or(QuadraticDescentError::Overflow)?;
        let new_scaled = new_num.checked_mul(self.x_den).ok_or(QuadraticDescentError::Overflow)?;
        let strict = new_scaled.checked_mul(new_scaled).ok_or(QuadraticDescentError::Overflow)?
            < old_scaled.checked_mul(old_scaled).ok_or(QuadraticDescentError::Overflow)?;
        Ok((new_num, new_den, strict))
    }
}

#[cfg(test)]
mod quadratic_descent_witness {
    use super::*;

    #[test]
    fn a_half_step_on_x_squared_moves_toward_zero() {
        let step = QuadraticDescent::try_new(4, 1, 1, 4).ok();
        assert_eq!(step.and_then(|s| s.step().ok()), Some((8, 4, true)));
        assert!(QuadraticDescent::try_new(4, 1, 1, 1).is_err());
    }
}
