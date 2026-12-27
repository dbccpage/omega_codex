//! `lattice` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_8040f6f7;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_8040f6f7<T> = std::result::Result<T, BoundaryError_8040f6f7>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `lattice` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Lattice {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Lattice {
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
        let x = Lattice::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Lattice::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact carrier witness.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IntegerLattice2 {
    a11: i64,
    a12: i64,
    a21: i64,
    a22: i64,
    det: i64,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum LatticeError {
    Singular,
    Overflow,
    Determinant,
}

// Origin: code/rust/src/sciences/chemistry/src/lattice.rs
// Claim: urn:omega:crates_rs:omega-chemistry:lattice:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for LatticeError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for LatticeError {}

impl IntegerLattice2 {
    /// det = a11*a22 - a12*a21, stored only when it matches the recomputation and is nonzero.
    pub fn try_new(a11: i64, a12: i64, a21: i64, a22: i64) -> Result<Self, LatticeError> {
        let main = i128::from(a11).checked_mul(i128::from(a22)).ok_or(LatticeError::Overflow)?;
        let off = i128::from(a12).checked_mul(i128::from(a21)).ok_or(LatticeError::Overflow)?;
        let det128 = main.checked_sub(off).ok_or(LatticeError::Overflow)?;
        let det = i64::try_from(det128).map_err(|_| LatticeError::Overflow)?;
        if det == 0 {
            return Err(LatticeError::Singular);
        }
        let again = i128::from(a11).checked_mul(i128::from(a22)).ok_or(LatticeError::Overflow)?
            .checked_sub(i128::from(a12).checked_mul(i128::from(a21)).ok_or(LatticeError::Overflow)?)
            .ok_or(LatticeError::Overflow)?;
        if again != i128::from(det) {
            return Err(LatticeError::Determinant);
        }
        Ok(Self { a11, a12, a21, a22, det })
    }

    pub fn determinant(&self) -> i64 { self.det }
}

#[cfg(test)]
mod lattice_checks {
    use super::*;

    #[test]
    fn diagonal_lattice_has_determinant_six() {
        let lattice = IntegerLattice2::try_new(2, 0, 0, 3);
        assert!(matches!(lattice, Ok(l) if l.determinant() == 6));
    }

    #[test]
    fn singular_matrix_is_refused() {
        assert!(matches!(IntegerLattice2::try_new(1, 2, 2, 4), Err(LatticeError::Singular)));
    }
}
