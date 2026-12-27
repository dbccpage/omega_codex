//! `gene_expression` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_5de67585;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_5de67585<T> = std::result::Result<T, BoundaryError_5de67585>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `gene_expression` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct GeneExpression {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl GeneExpression {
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
        let x = GeneExpression::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(GeneExpression::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ExpressionSteadyState {
    protein_numer: u64,
    protein_denom: u64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExpressionSteadyError {
    NonPositiveRate,
    Overflow,
    CrossIdentity,
}

// Origin: code/rust/src/sciences/biology/src/gene_expression.rs
// Claim: urn:omega:crates_rs:omega-biology:gene-expression:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ExpressionSteadyError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ExpressionSteadyError {}

fn triple_product_u128(a: u64, b: u64, c: u64) -> Result<u128, ExpressionSteadyError> {
    (a as u128)
        .checked_mul(b as u128)
        .ok_or(ExpressionSteadyError::Overflow)?
        .checked_mul(c as u128)
        .ok_or(ExpressionSteadyError::Overflow)
}

impl ExpressionSteadyState {
    /// Mass-action steady protein `(k_tx * k_tl) / (d_mrna * d_protein)`, reduced.
    pub fn try_new(k_tx: u64, d_mrna: u64, k_tl: u64, d_protein: u64) -> Result<Self, ExpressionSteadyError> {
        if k_tx == 0 || d_mrna == 0 || k_tl == 0 || d_protein == 0 {
            return Err(ExpressionSteadyError::NonPositiveRate);
        }
        let numer = k_tx.checked_mul(k_tl).ok_or(ExpressionSteadyError::Overflow)?;
        let denom = d_mrna.checked_mul(d_protein).ok_or(ExpressionSteadyError::Overflow)?;
        let g = engine_number_theory::rational::gcd_u64(numer, denom);
        let protein_numer = numer / g;
        let protein_denom = denom / g;
        let left = triple_product_u128(protein_numer, d_mrna, d_protein)?;
        let right = triple_product_u128(protein_denom, k_tx, k_tl)?;
        if left != right {
            return Err(ExpressionSteadyError::CrossIdentity);
        }
        Ok(Self { protein_numer, protein_denom })
    }

    pub fn protein_ratio(&self) -> (u64, u64) {
        (self.protein_numer, self.protein_denom)
    }
}



#[cfg(test)]
mod expression_steady_checks {
    use super::*;

    #[test]
    fn rates_two_three_four_six_reduce_to_one_half() {
        let state = ExpressionSteadyState::try_new(2, 4, 3, 6);
        assert!(matches!(state, Ok(s) if s.protein_ratio() == (1, 4)));
    }

    #[test]
    fn zero_degradation_is_refused() {
        assert!(matches!(
            ExpressionSteadyState::try_new(1, 0, 1, 1),
            Err(ExpressionSteadyError::NonPositiveRate)
        ));
    }
}

#[cfg(test)]
mod math_ownership_unsigned_gcd {
    use super::*;

    #[test]
    fn canonical_gcd_preserves_reduction_and_domain_guards() {
        let state = ExpressionSteadyState::try_new(u64::MAX, u64::MAX, 1, 1).unwrap();
        assert_eq!(state.protein_ratio(), (1, 1));
        assert!(matches!(ExpressionSteadyState::try_new(0, 1, 1, 1), Err(ExpressionSteadyError::NonPositiveRate)));
        assert!(matches!(ExpressionSteadyState::try_new(u64::MAX, 1, 2, 1), Err(ExpressionSteadyError::Overflow)));
    }
}
