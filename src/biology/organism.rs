//! `organism` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `organism` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Organism {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Organism {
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

// Origin: code/rust/src/sciences/biology/src/organism.rs
// Claim: urn:omega:crates_rs:omega-biology:organism:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda498f1e0 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda498f1e0` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora498f1e0 {
    /// Refused because `admitted_items` was zero.
    EmptyAdmission,
    /// Refused because `capacity_bound` was zero.
    CapacityZero,
    /// Refused because `admitted_items` exceeded `capacity_bound`.
    ExceedsCapacity {
        /// Requested item count.
        admitted_items: u64,
        /// Declared maximum capacity.
        capacity_bound: u64,
    },
}

#[allow(dead_code, missing_docs)]
impl BoundaryErrora498f1e0 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora498f1e0 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora498f1e0 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda498f1e0 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora498f1e0> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora498f1e0::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora498f1e0::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora498f1e0::ExceedsCapacity {
                admitted_items,
                capacity_bound,
            });
        }
        Ok(Self {
            admitted_items,
            capacity_bound,
        })
    }

    /// Returns the admitted item count.
    pub const fn admitted_items(&self) -> u64 {
        self.admitted_items
    }

    /// Returns the declared capacity bound.
    pub const fn capacity_bound(&self) -> u64 {
        self.capacity_bound
    }

    /// Returns the remaining capacity (`capacity_bound - admitted_items`).
    pub const fn remaining_capacity(&self) -> u64 {
        self.capacity_bound.saturating_sub(self.admitted_items)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn new_and_fence() {
        let x = Organism::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Organism::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartCensusError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl PartCensusError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self { Self { kind, left, right } }
    pub const fn kind(&self) -> &'static str { self.kind }
    pub const fn left(&self) -> u128 { self.left }
    pub const fn right(&self) -> u128 { self.right }
}

/// Positive part multiplicities whose checked sum is the organism degree.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct PartCensus {
    degree: u64,
    parts: u64,
}

impl PartCensus {
    pub fn try_from_parts(part_counts: &[u64]) -> Result<Self, PartCensusError> {
        if part_counts.is_empty() {
            return Err(PartCensusError::new("an organism part census is nonempty", 0, 0));
        }
        let mut degree = 0u64;
        for count in part_counts {
            if *count == 0 {
                return Err(PartCensusError::new("a part multiplicity is positive", 0, u128::from(*count)));
            }
            degree = degree.checked_add(*count).ok_or_else(|| PartCensusError::new("degree overflow", u128::from(degree), u128::from(*count)))?;
        }
        let parts = u64::try_from(part_counts.len()).map_err(|_| PartCensusError::new("part count exceeds u64", part_counts.len() as u128, u128::from(u64::MAX)))?;
        Ok(Self { degree, parts })
    }

    pub const fn degree(&self) -> u64 { self.degree }
    pub const fn parts(&self) -> u64 { self.parts }
}

#[cfg(test)]
mod part_census_checks {
    use super::PartCensus;

    #[test]
    fn part_counts_sum_to_the_degree() {
        let census = PartCensus::try_from_parts(&[2, 3, 1]);
        assert_eq!(census.as_ref().map(PartCensus::degree), Ok(6));
        assert_eq!(census.as_ref().map(PartCensus::parts), Ok(3));
    }

    #[test]
    fn a_zero_part_is_refused() {
        assert_eq!(PartCensus::try_from_parts(&[2, 0]).map(|_| ()).map_err(|e| e.kind()), Err("a part multiplicity is positive"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_a498f1e0 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecorda498f1e0::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecorda498f1e0::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecorda498f1e0::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecorda498f1e0::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecorda498f1e0::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrora498f1e0::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrora498f1e0::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
