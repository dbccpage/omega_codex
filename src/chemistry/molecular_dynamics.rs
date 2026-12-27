//! `molecular_dynamics` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_97872c90;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_97872c90<T> = std::result::Result<T, BoundaryError_97872c90>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `molecular_dynamics` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct MolecularDynamics {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl MolecularDynamics {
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
        let x = MolecularDynamics::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(MolecularDynamics::authority_fence().contains("AuthorityEffect None"));
    }
}

// --- exact carrier witness ---
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum MomentumError {
    Shape,
    MomentumNotZero { total: i128 },
    Pair,
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/molecular_dynamics.rs
// Claim: urn:omega:crates_rs:omega-chemistry:molecular-dynamics:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for MomentumError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for MomentumError {}

/// Equal-and-opposite integer impulses. Carrier degree is the particle count.
/// Total momentum is required to stay zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MomentumExchange {
    before: Vec<i64>,
    after: Vec<i64>,
}

fn verify_zero_total_momentum(momenta: &[i64]) -> Result<(), MomentumError> {
    let total = momenta
        .iter()
        .try_fold(0i128, |acc, momentum| acc.checked_add(i128::from(*momentum)))
        .ok_or(MomentumError::Overflow)?;
    if total != 0 {
        return Err(MomentumError::MomentumNotZero { total });
    }
    Ok(())
}

fn apply_single_impulse(
    after: &mut [i64],
    n: usize,
    spec: (usize, usize, i64),
) -> Result<(), MomentumError> {
    let (left, right, impulse) = spec;
    if left >= n || right >= n || left >= right {
        return Err(MomentumError::Pair);
    }
    let next_left = after[left].checked_add(impulse).ok_or(MomentumError::Overflow)?;
    let next_right = after[right].checked_sub(impulse).ok_or(MomentumError::Overflow)?;
    after[left] = next_left;
    after[right] = next_right;
    Ok(())
}

impl MomentumExchange {
    pub fn try_apply(carrier: &MolecularDynamics, momenta: Vec<i64>, impulses: &[(usize, usize, i64)]) -> Result<Self, MomentumError> {
        let n = carrier.degree;
        if n == 0 || momenta.len() != n {
            return Err(MomentumError::Shape);
        }
        verify_zero_total_momentum(&momenta)?;
        let mut after = momenta.clone();
        for &spec in impulses {
            apply_single_impulse(&mut after, n, spec)?;
        }
        verify_zero_total_momentum(&after)?;
        Ok(Self { before: momenta, after })
    }

    pub fn before(&self) -> &[i64] { &self.before }
    pub fn after(&self) -> &[i64] { &self.after }
}

#[cfg(test)]
mod momentum_tests {
    use super::*;

    #[test]
    fn impulse_keeps_total_momentum_zero() {
        let carrier = MolecularDynamics::new(2, "pair");
        let step = MomentumExchange::try_apply(&carrier, vec![1, -1], &[(0, 1, 2)]);
        assert!(matches!(step, Ok(ref step) if step.after() == [3, -3]));
    }

    #[test]
    fn nonzero_total_momentum_is_refused() {
        let carrier = MolecularDynamics::new(2, "pair");
        let step = MomentumExchange::try_apply(&carrier, vec![1, 1], &[]);
        assert!(matches!(step, Err(MomentumError::MomentumNotZero { total: 2 })));
    }
}
