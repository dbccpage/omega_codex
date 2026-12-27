//! `chirality` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_ad4973d3;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_ad4973d3<T> = std::result::Result<T, BoundaryError_ad4973d3>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `chirality` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Chirality {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Chirality {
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
        let x = Chirality::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Chirality::authority_fence().contains("AuthorityEffect None"));
    }
}

// Exact invariant envelope.
// Origin: code/rust/src/sciences/chemistry/src/chirality.rs
// Claim: urn:omega:chemistry:chirality:permutation-parity:v1
// AuthorityEffect: None

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ChiralityParity {
    priorities: Vec<u32>,
    inversions: u64,
    parity: i8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ChiralityParityError {
    EmptyLabel,
    DegreeMismatch { degree: usize, priorities: usize },
    NotAPermutation,
    InversionOverflow,
}

// Origin: code/rust/src/sciences/chemistry/src/chirality.rs
// Claim: urn:omega:crates_rs:omega-chemistry:chirality:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for ChiralityParityError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for ChiralityParityError {}

fn inversion_count(priorities: &[u32]) -> Result<u64, ChiralityParityError> {
    let mut inversions = 0u64;
    for (index, left) in priorities.iter().enumerate() {
        for right in priorities.iter().skip(index + 1) {
            if left > right {
                inversions = inversions.checked_add(1).ok_or(ChiralityParityError::InversionOverflow)?;
            }
        }
    }
    Ok(inversions)
}

fn is_one_to_n(priorities: &[u32]) -> bool {
    let Ok(n) = u32::try_from(priorities.len()) else { return false };
    let mut seen = vec![false; priorities.len()];
    for priority in priorities {
        if *priority == 0 || *priority > n {
            return false;
        }
        let Some(slot) = priority.checked_sub(1).and_then(|value| usize::try_from(value).ok()) else {
            return false;
        };
        match seen.get_mut(slot) {
            Some(flag) if !*flag => *flag = true,
            _ => return false,
        }
    }
    true
}

impl ChiralityParity {
    pub fn try_from_carrier(
        carrier: &Chirality,
        priorities: &[u32],
    ) -> Result<Self, ChiralityParityError> {
        if carrier.label.is_empty() {
            return Err(ChiralityParityError::EmptyLabel);
        }
        if carrier.degree != priorities.len() || !is_one_to_n(priorities) {
            return Err(if carrier.degree != priorities.len() {
                ChiralityParityError::DegreeMismatch {
                    degree: carrier.degree,
                    priorities: priorities.len(),
                }
            } else {
                ChiralityParityError::NotAPermutation
            });
        }
        let inversions = inversion_count(priorities)?;
        let parity = if priorities.len() < 2 {
            0
        } else if inversions % 2 == 0 {
            1
        } else {
            -1
        };
        Ok(Self { priorities: priorities.to_vec(), inversions, parity })
    }

    pub fn parity(&self) -> i8 { self.parity }
    pub fn inversions(&self) -> u64 { self.inversions }

    pub fn parity_matches_inversions(&self) -> Result<bool, ChiralityParityError> {
        let inversions = inversion_count(&self.priorities)?;
        let parity = if self.priorities.len() < 2 { 0 } else if inversions % 2 == 0 { 1 } else { -1 };
        Ok(inversions == self.inversions && parity == self.parity)
    }
}

#[cfg(test)]
mod chirality_parity_tests {
    use super::*;

    #[test]
    fn odd_permutation_is_negative() {
        let carrier = Chirality::new(3, "tetra");
        let witness = ChiralityParity::try_from_carrier(&carrier, &[1, 3, 2]);
        assert!(matches!(witness, Ok(ref w) if w.parity() == -1 && w.inversions() == 1));
        let check = witness.and_then(|w| w.parity_matches_inversions());
        assert!(matches!(check, Ok(true)));
    }

    #[test]
    fn refuses_a_repeated_priority() {
        let carrier = Chirality::new(3, "tetra");
        let witness = ChiralityParity::try_from_carrier(&carrier, &[1, 1, 2]);
        assert!(matches!(witness, Err(ChiralityParityError::NotAPermutation)));
    }
}
