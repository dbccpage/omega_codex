//! `kernel_method` — finite dual-face object for `omega_machine_learning`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_6c9713db;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_6c9713db<T> = std::result::Result<T, BoundaryError_6c9713db>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `kernel_method` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct KernelMethod {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl KernelMethod {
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
        let x = KernelMethod::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(KernelMethod::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GramError {
    Shape,
    Asymmetric { row: usize, column: usize },
    NonPositiveDiagonal { index: usize },
    CauchyViolation { row: usize, column: usize },
    Overflow,
}

// Origin: code/rust/src/sciences/machine_learning/src/kernel_method.rs
// Claim: urn:omega:crates_rs:omega-machine-learning:kernel-method:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for GramError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for GramError {}

/// Integer Gram matrix obeying symmetry, positive diagonal, and every 2×2
/// principal Cauchy–Schwarz minor. Carrier degree is the point count.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CauchyGram {
    entries: Vec<i64>,
    dimension: usize,
}

fn check_cauchy_minor(
    entries: &[i64],
    n: usize,
    row: usize,
    column: usize,
    left: i128,
) -> Result<(), GramError> {
    let diag_row = i128::from(*entries.get(row * n + row).ok_or(GramError::Shape)?);
    let diag_column = i128::from(*entries.get(column * n + column).ok_or(GramError::Shape)?);
    let product = diag_row.checked_mul(diag_column).ok_or(GramError::Overflow)?;
    let cross = left.checked_mul(left).ok_or(GramError::Overflow)?;
    if product < cross {
        return Err(GramError::CauchyViolation { row, column });
    }
    Ok(())
}

fn check_gram_pair(entries: &[i64], n: usize, row: usize, column: usize) -> Result<(), GramError> {
    let left = i128::from(*entries.get(row * n + column).ok_or(GramError::Shape)?);
    let right = i128::from(*entries.get(column * n + row).ok_or(GramError::Shape)?);
    if left != right {
        return Err(GramError::Asymmetric { row, column });
    }
    if row == column {
        if left <= 0 {
            return Err(GramError::NonPositiveDiagonal { index: row });
        }
        return Ok(());
    }
    check_cauchy_minor(entries, n, row, column, left)
}

impl CauchyGram {
    pub fn try_from_carrier(carrier: &KernelMethod, entries: Vec<i64>) -> Result<Self, GramError> {
        let n = carrier.degree;
        let cells = n.checked_mul(n).ok_or(GramError::Overflow)?;
        if n == 0 || entries.len() != cells {
            return Err(GramError::Shape);
        }
        for row in 0..n {
            for column in row..n {
                check_gram_pair(&entries, n, row, column)?;
            }
        }
        Ok(Self { entries, dimension: n })
    }

    pub fn dimension(&self) -> usize { self.dimension }
    pub fn entries(&self) -> &[i64] { &self.entries }
}

#[cfg(test)]
mod gram_tests {
    use super::*;

    #[test]
    fn a_positive_definite_pair_passes_cauchy() {
        let carrier = KernelMethod::new(2, "gram");
        let gram = CauchyGram::try_from_carrier(&carrier, vec![2, 1, 1, 2]);
        assert!(matches!(gram, Ok(ref gram) if gram.dimension() == 2));
    }

    #[test]
    fn a_cauchy_violation_is_refused() {
        let carrier = KernelMethod::new(2, "gram");
        let gram = CauchyGram::try_from_carrier(&carrier, vec![1, 3, 3, 1]);
        assert!(matches!(gram, Err(GramError::CauchyViolation { row: 0, column: 1 })));
    }
}
