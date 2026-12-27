//! `information_economics` — finite dual-face object for `omega_economics`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1bfe0513;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1bfe0513<T> = std::result::Result<T, BoundaryError_1bfe0513>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `information_economics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct InformationEconomics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl InformationEconomics {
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

// Origin: code/rust/src/sciences/economics/src/information_economics.rs
// Claim: urn:omega:crates_rs:omega-economics:information-economics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = InformationEconomics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(InformationEconomics::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact value of perfect information for a finite state-action payoff table.
///
/// Counts are the prior. Payoffs are row-major `actions * states`.
/// The stored value is `(perfect - best_prior) / total_count` in lowest terms, and it is nonnegative.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ValueOfInformation {
    numerator: i128,
    denominator: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InformationError {
    Shape,
    Prior,
    Overflow,
    Negative,
}

impl std::fmt::Display for InformationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Shape => write!(f, "payoffs must cover every state-action pair"),
            Self::Prior => write!(f, "prior counts must be nonempty and not all zero"),
            Self::Overflow => write!(f, "checked expected-utility overflow"),
            Self::Negative => write!(f, "value of information was negative"),
        }
    }
}

impl std::error::Error for InformationError {}

fn sum_prior_counts(counts: &[u64]) -> Result<i128, InformationError> {
    let mut total = 0i128;
    for count in counts {
        total = total.checked_add(i128::from(*count)).ok_or(InformationError::Overflow)?;
    }
    if total <= 0 {
        return Err(InformationError::Prior);
    }
    Ok(total)
}

fn action_expected_utility(
    action: usize,
    counts: &[u64],
    payoffs: &[i64],
) -> Result<i128, InformationError> {
    let mut acc = 0i128;
    for (state, count) in counts.iter().enumerate() {
        let payoff = i128::from(*payoffs.get(action * counts.len() + state).ok_or(InformationError::Shape)?);
        let term = payoff.checked_mul(i128::from(*count)).ok_or(InformationError::Overflow)?;
        acc = acc.checked_add(term).ok_or(InformationError::Overflow)?;
    }
    Ok(acc)
}

fn best_prior_utility(
    counts: &[u64],
    actions: usize,
    payoffs: &[i64],
) -> Result<i128, InformationError> {
    let mut best_prior: Option<i128> = None;
    for action in 0..actions {
        let acc = action_expected_utility(action, counts, payoffs)?;
        best_prior = Some(best_prior.map_or(acc, |best| best.max(acc)));
    }
    best_prior.ok_or(InformationError::Shape)
}

fn best_state_payoff(
    state: usize,
    states: usize,
    actions: usize,
    payoffs: &[i64],
) -> Result<i128, InformationError> {
    let mut best_here: Option<i128> = None;
    for action in 0..actions {
        let payoff = i128::from(*payoffs.get(action * states + state).ok_or(InformationError::Shape)?);
        best_here = Some(best_here.map_or(payoff, |best| best.max(payoff)));
    }
    best_here.ok_or(InformationError::Shape)
}

fn perfect_info_utility(
    counts: &[u64],
    actions: usize,
    payoffs: &[i64],
) -> Result<i128, InformationError> {
    let mut perfect = 0i128;
    for (state, count) in counts.iter().enumerate() {
        let best_here = best_state_payoff(state, counts.len(), actions, payoffs)?;
        let term = best_here.checked_mul(i128::from(*count)).ok_or(InformationError::Overflow)?;
        perfect = perfect.checked_add(term).ok_or(InformationError::Overflow)?;
    }
    Ok(perfect)
}

fn reduce_voi_fraction(
    perfect: i128,
    prior: i128,
    total: i128,
) -> Result<(i128, i128), InformationError> {
    let numerator = perfect.checked_sub(prior).ok_or(InformationError::Overflow)?;
    if numerator < 0 {
        return Err(InformationError::Negative);
    }
    let g = engine_number_theory::rational::checked_positive_gcd_i128(numerator, total)
        .map_err(|_| InformationError::Overflow)?;
    Ok((numerator / g, total / g))
}

impl ValueOfInformation {
    pub fn perfect(counts: &[u64], actions: usize, payoffs: &[i64]) -> Result<Self, InformationError> {
        let expected_len = actions.checked_mul(counts.len()).ok_or(InformationError::Overflow)?;
        if actions == 0 || counts.is_empty() || payoffs.len() != expected_len {
            return Err(InformationError::Shape);
        }
        let total = sum_prior_counts(counts)?;
        let prior = best_prior_utility(counts, actions, payoffs)?;
        let perfect = perfect_info_utility(counts, actions, payoffs)?;
        let (numerator, denominator) = reduce_voi_fraction(perfect, prior, total)?;
        Ok(Self {
            numerator,
            denominator,
        })
    }

    pub fn numerator(&self) -> i128 {
        self.numerator
    }

    pub fn denominator(&self) -> i128 {
        self.denominator
    }
}

#[cfg(test)]
mod exact_information_tests {
    use super::*;

    #[test]
    fn symmetric_matching_pennies_payoff_has_value_one() {
        let voi = ValueOfInformation::perfect(&[1, 1], 2, &[2, 0, 0, 2]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(voi.numerator(), 1);
        assert_eq!(voi.denominator(), 1);
    }

    #[test]
    fn a_null_action_has_zero_value() {
        let voi = ValueOfInformation::perfect(&[3, 1], 1, &[4, 4]).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!((voi.numerator(), voi.denominator()), (0, 1));
    }
}

#[cfg(test)]
mod gcd_math_ownership {
    use super::*;
    #[test]
    fn wide_public_value_and_divisor_keep_exact_fraction_parts() {
        let value =
            ValueOfInformation::perfect(&[u64::MAX, 1], 2, &[i64::MAX, 0, 0, i64::MAX]).unwrap();
        assert_eq!(
            (value.numerator(), value.denominator()),
            (i128::from(i64::MAX), 1i128 << 64)
        );
        let zero = ValueOfInformation::perfect(&[u64::MAX, 1], 1, &[5, 5]).unwrap();
        assert_eq!((zero.numerator(), zero.denominator()), (0, 1));
        let wide = 1i128 << 100;
        assert_eq!(reduce_voi_fraction(wide * 3, 0, wide * 5), Ok((3, 5)));
    }
    #[test]
    fn shape_prior_negative_and_overflow_refusals_keep_order() {
        assert_eq!(
            ValueOfInformation::perfect(&[], 0, &[]),
            Err(InformationError::Shape)
        );
        assert_eq!(
            ValueOfInformation::perfect(&[0, 0], 1, &[1, 1]),
            Err(InformationError::Prior)
        );
        assert_eq!(
            ValueOfInformation::perfect(&[1, 1], usize::MAX, &[]),
            Err(InformationError::Overflow)
        );
        assert_eq!(
            reduce_voi_fraction(0, 1, 0),
            Err(InformationError::Negative)
        );
        assert_eq!(
            reduce_voi_fraction(i128::MAX, -1, 1),
            Err(InformationError::Overflow)
        );
        assert_eq!(
            reduce_voi_fraction(0, 0, 0),
            Err(InformationError::Overflow)
        );
        assert_eq!(
            reduce_voi_fraction(0, 0, i128::MIN),
            Err(InformationError::Overflow)
        );
    }
}
