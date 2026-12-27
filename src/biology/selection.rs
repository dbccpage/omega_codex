//! `selection` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8898d99b;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8898d99b<T> = std::result::Result<T, BoundaryError_8898d99b>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `selection` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Selection {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Selection {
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

// Origin: code/rust/src/sciences/biology/src/selection.rs
// Claim: urn:omega:crates_rs:omega-biology:selection:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.
// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Selection::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Selection::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Exact viability-selection change in type-1 frequency.
///
/// `Δp = n1 n2 (w1 - w2) / ((n1 + n2) (n1 w1 + n2 w2))`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ViabilityDelta {
    numerator: i128,
    denominator: i128,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SelectionError {
    Count,
    Fitness,
    Overflow,
}

impl std::fmt::Display for SelectionError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Count => write!(f, "both type counts must be positive"),
            Self::Fitness => write!(f, "both fitness weights must be positive"),
            Self::Overflow => write!(f, "checked selection arithmetic overflow"),
        }
    }
}

impl std::error::Error for SelectionError {}

fn validate_positive_inputs(n1: u64, n2: u64, w1: u64, w2: u64) -> Result<(), SelectionError> {
    if n1 == 0 || n2 == 0 {
        return Err(SelectionError::Count);
    }
    if w1 == 0 || w2 == 0 {
        return Err(SelectionError::Fitness);
    }
    Ok(())
}

impl ViabilityDelta {
    pub fn from_counts(n1: u64, n2: u64, w1: u64, w2: u64) -> Result<Self, SelectionError> {
        validate_positive_inputs(n1, n2, w1, w2)?;
        let n1 = i128::from(n1);
        let n2 = i128::from(n2);
        let w1 = i128::from(w1);
        let w2 = i128::from(w2);
        let gap = w1.checked_sub(w2).ok_or(SelectionError::Overflow)?;
        let num = n1
            .checked_mul(n2)
            .and_then(|prod| prod.checked_mul(gap))
            .ok_or(SelectionError::Overflow)?;
        let population = n1.checked_add(n2).ok_or(SelectionError::Overflow)?;
        let mean = n1
            .checked_mul(w1)
            .and_then(|left| n2.checked_mul(w2).and_then(|right| left.checked_add(right)))
            .ok_or(SelectionError::Overflow)?;
        let den = population.checked_mul(mean).ok_or(SelectionError::Overflow)?;
        let g = engine_number_theory::rational::checked_positive_gcd_i128(num, den)
            .map_err(|_| SelectionError::Overflow)?;
        Ok(Self {
            numerator: num / g,
            denominator: den / g,
        })
    }

    pub fn fraction(&self) -> (i128, i128) {
        (self.numerator, self.denominator)
    }
}

#[cfg(test)]
mod exact_selection_tests {
    use super::*;

    #[test]
    fn advantage_raises_type_one_by_one_sixth() {
        let delta = ViabilityDelta::from_counts(1, 1, 2, 1).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(delta.fraction(), (1, 6));
    }

    #[test]
    fn equal_fitness_is_stationary() {
        let delta = ViabilityDelta::from_counts(4, 7, 3, 3).map_or_else(|_| loop { assert!(false); }, |value| value);
        assert_eq!(delta.fraction(), (0, 1));
    }
}

#[cfg(test)]
mod gcd_math_ownership {
    use super::*;
    #[test]
    fn wide_fitness_keeps_signed_and_zero_fraction_parts() {
        let wide = 1u64 << 63;
        let numerator = (1i128 << 63) - 1;
        let denominator = (1i128 << 64) + 2;
        assert_eq!(
            ViabilityDelta::from_counts(1, 1, wide, 1)
                .unwrap()
                .fraction(),
            (numerator, denominator)
        );
        assert_eq!(
            ViabilityDelta::from_counts(1, 1, 1, wide)
                .unwrap()
                .fraction(),
            (-numerator, denominator)
        );
        assert_eq!(
            ViabilityDelta::from_counts(1, 1, u64::MAX, u64::MAX)
                .unwrap()
                .fraction(),
            (0, 1)
        );
    }
    #[test]
    fn count_fitness_and_checked_product_refusals_keep_order() {
        assert_eq!(
            ViabilityDelta::from_counts(0, 1, 0, 0),
            Err(SelectionError::Count)
        );
        assert_eq!(
            ViabilityDelta::from_counts(1, 1, 0, 0),
            Err(SelectionError::Fitness)
        );
        assert_eq!(
            ViabilityDelta::from_counts(u64::MAX, u64::MAX, u64::MAX, 1),
            Err(SelectionError::Overflow)
        );
    }
}
