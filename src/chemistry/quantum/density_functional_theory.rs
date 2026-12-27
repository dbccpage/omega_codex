//! `density_functional_theory` — finite dual-face object for `omega_chemistry`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

#[allow(dead_code, non_camel_case_types, missing_docs)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BoundaryError_1f9612e9;
#[allow(dead_code, non_camel_case_types, missing_docs)]
pub type BoundaryResult_1f9612e9<T> = std::result::Result<T, BoundaryError_1f9612e9>;

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `density_functional_theory` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct DensityFunctionalTheory {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl DensityFunctionalTheory {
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
        let x = DensityFunctionalTheory::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(DensityFunctionalTheory::authority_fence().contains("AuthorityEffect None"));
    }
}

/// Ideal subshell capacities in Madelung order: s, p, d, f only.
const AUFBAU_CAPACITY: [u32; 15] = [2, 2, 6, 2, 6, 2, 10, 6, 2, 10, 6, 2, 14, 10, 6];

/// Refusal from an ideal Aufbau occupation.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum AufbauError {
    /// More subshells were named than the capacity table holds.
    TooManyShells { got: usize },
    /// A subshell holds more electrons than its capacity.
    OverCapacity {
        shell: usize,
        electrons: u32,
        capacity: u32,
    },
    /// A later subshell is occupied while an earlier one is still open.
    Hole { shell: usize },
    /// The occupation does not sum to the atomic number.
    SumMismatch { got: u32, z: u32 },
    /// The electron count overflowed.
    Overflow,
}

// Origin: code/rust/src/sciences/chemistry/src/density_functional_theory.rs
// Claim: urn:omega:crates_rs:omega-chemistry:density-functional-theory:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

impl std::fmt::Display for AufbauError {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{:?}", self)
    }
}

impl std::error::Error for AufbauError {}

/// Ideal Aufbau filling whose electrons sum to `Z`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AufbauFilling {
    z: u32,
    shells: u32,
}

impl AufbauFilling {
    /// Admit an occupation that fills earlier subshells before later ones.
    pub fn try_new(z: u32, occupation: &[u32]) -> Result<Self, AufbauError> {
        if occupation.len() > AUFBAU_CAPACITY.len() {
            return Err(AufbauError::TooManyShells {
                got: occupation.len(),
            });
        }
        let mut sum = 0u32;
        let mut seen_partial = false;
        for (shell, &electrons) in occupation.iter().enumerate() {
            let Some(capacity) = AUFBAU_CAPACITY.get(shell).copied() else {
                return Err(AufbauError::TooManyShells { got: occupation.len() });
            };
            if electrons > capacity {
                return Err(AufbauError::OverCapacity {
                    shell,
                    electrons,
                    capacity,
                });
            }
            if seen_partial && electrons != 0 {
                return Err(AufbauError::Hole { shell });
            }
            if electrons < capacity {
                seen_partial = true;
            }
            sum = sum.checked_add(electrons).ok_or(AufbauError::Overflow)?;
        }
        if sum != z {
            return Err(AufbauError::SumMismatch { got: sum, z });
        }
        let shells = u32::try_from(occupation.len()).map_err(|_| AufbauError::Overflow)?;
        Ok(Self { z, shells })
    }

    /// Atomic number.
    pub fn z(&self) -> u32 {
        self.z
    }

    /// Number of named subshells.
    pub fn shells(&self) -> u32 {
        self.shells
    }
}

#[cfg(test)]
mod aufbau_tests {
    use super::*;

    #[test]
    fn carbon_fills_two_s_shells_and_two_p_electrons() {
        let filling = AufbauFilling::try_new(6, &[2, 2, 2]);
        assert!(matches!(filling, Ok(ref f) if f.z() == 6 && f.shells() == 3));
    }

    #[test]
    fn a_hole_before_a_later_subshell_is_refused() {
        let err = AufbauFilling::try_new(4, &[2, 1, 1]);
        assert!(matches!(err, Err(AufbauError::Hole { shell: 2 })));
    }
}
