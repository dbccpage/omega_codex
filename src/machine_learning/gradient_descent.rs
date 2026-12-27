//! `gradient_descent` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_cc158422;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_cc158422<T> = std::result::Result<T, BoundaryError_cc158422>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `gradient_descent` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GradientDescent {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GradientDescent {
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
        let x = GradientDescent::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GradientDescent::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Refusal from an exact integer line search.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum DescentError {
    /// Leading coefficient is not strictly positive.
    NotStrictlyConvex,
    /// Checked arithmetic overflowed.
    Overflow,
    /// The candidate is larger than a neighbor.
    NotLocalMin { x: i128 },
}

// Origin: code/rust/src/sciences/machine_learning/src/gradient_descent.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:gradient-descent:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for DescentError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for DescentError {}

/// Integer minimizer of `a x^2 + b x`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerMinimizer {
    x: i128,
    value: i128,
}

fn quadratic(a: i128, b: i128, x: i128) -> Result<i128, DescentError> {
    let square = x.checked_mul(x).ok_or(DescentError::Overflow)?;
    let ax2 = a.checked_mul(square).ok_or(DescentError::Overflow)?;
    let bx = b.checked_mul(x).ok_or(DescentError::Overflow)?;
    ax2.checked_add(bx).ok_or(DescentError::Overflow)
}

fn candidate_minimizer(a: i128, b: i128) -> Result<(i128, i128), DescentError> {
    let two_a = a.checked_mul(2).ok_or(DescentError::Overflow)?;
    let neg_b = b.checked_neg().ok_or(DescentError::Overflow)?;
    let floor_vertex = neg_b.div_euclid(two_a);
    let right = floor_vertex.checked_add(1).ok_or(DescentError::Overflow)?;
    let f_floor = quadratic(a, b, floor_vertex)?;
    let f_right = quadratic(a, b, right)?;
    if f_right < f_floor {
        Ok((right, f_right))
    } else {
        Ok((floor_vertex, f_floor))
    }
}

fn verify_local_min(a: i128, b: i128, x: i128, value: i128) -> Result<(), DescentError> {
    let f_minus = quadratic(a, b, x.checked_sub(1).ok_or(DescentError::Overflow)?)?;
    let f_plus = quadratic(a, b, x.checked_add(1).ok_or(DescentError::Overflow)?)?;
    if value > f_minus || value > f_plus {
        return Err(DescentError::NotLocalMin { x });
    }
    Ok(())
}

impl IntegerMinimizer {
    /// Minimize `a x^2 + b x` over the integers. Ties keep the smaller index.
    pub fn try_minimize(a: i64, b: i64) -> Result<Self, DescentError> {
        if a <= 0 {
            return Err(DescentError::NotStrictlyConvex);
        }
        let a = i128::from(a);
        let b = i128::from(b);
        let (x, value) = candidate_minimizer(a, b)?;
        verify_local_min(a, b, x, value)?;
        Ok(Self { x, value })
    }

    /// Minimizing integer.
    pub fn x(&self) -> i128 {
        self.x
    }

    /// Objective value at `x`.
    pub fn value(&self) -> i128 {
        self.value
    }
}

#[cfg(test)]
mod minimizer_tests {
    use super::*;

    #[test]
    fn a_half_integer_vertex_keeps_the_smaller_tie() {
        let min = IntegerMinimizer::try_minimize(1, -3);
        assert!(matches!(min, Ok(ref m) if m.x() == 1 && m.value() == -2));
    }

    #[test]
    fn a_non_positive_leading_coefficient_is_refused() {
        let err = IntegerMinimizer::try_minimize(0, -3);
        assert!(matches!(err, Err(DescentError::NotStrictlyConvex)));
    }
}
