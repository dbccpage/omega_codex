//! `epidemiology` — finite dual-face object for `omega_biology`.
//!
//! AUTHORING_QUALITY: human_llm_best_effort_slop (best-effort dual-face scaffold; not human-canon math; not PROVED; not GlobalGreen).
//! **AuthorityEffect:** None.

/// Fence string (proposal).
pub const AUTHORITY_FENCE: &str =
    "AuthorityEffect None; not PROVED; not GlobalGreen; best-effort scaffold.";

/// Finite carrier for `epidemiology` (proposal; not full classical object).
#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Epidemiology {
    /// Degree / dimension / stage proxy (ℕ₀).
    pub degree: usize,
    /// Stable label / object id (finite string).
    pub label: String,
}

impl Epidemiology {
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

// Origin: code/rust/src/sciences/biology/src/epidemiology.rs
// Claim: urn:omega:crates_rs:omega-biology:epidemiology:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4678b1e1 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4678b1e1` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4678b1e1 {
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
impl BoundaryError4678b1e1 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4678b1e1 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4678b1e1 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4678b1e1 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4678b1e1> {
        if capacity_bound == 0 {
            return Err(BoundaryError4678b1e1::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4678b1e1::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4678b1e1::ExceedsCapacity {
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
        let x = Epidemiology::new(1, "test");
        assert_eq!(x.degree, 1);
        assert_eq!(x.label, "test");
        assert!(Epidemiology::authority_fence().contains("AuthorityEffect None"));
    }
}
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompartmentCensusError {
    kind: &'static str,
    left: u128,
    right: u128,
}

impl CompartmentCensusError {
    const fn new(kind: &'static str, left: u128, right: u128) -> Self {
        Self { kind, left, right }
    }

    pub const fn kind(&self) -> &'static str {
        self.kind
    }

    pub const fn left(&self) -> u128 {
        self.left
    }

    pub const fn right(&self) -> u128 {
        self.right
    }
}

/// Integer headcount of susceptible, infectious, and removed compartments.
/// The population is the checked sum, and a transfer preserves that sum.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct CompartmentCensus {
    susceptible: u64,
    infectious: u64,
    removed: u64,
    population: u64,
}

impl CompartmentCensus {
    pub fn try_new(
        susceptible: u64,
        infectious: u64,
        removed: u64,
    ) -> Result<Self, CompartmentCensusError> {
        let infected_pool = susceptible.checked_add(infectious).ok_or_else(|| {
            CompartmentCensusError::new(
                "population overflow",
                u128::from(susceptible),
                u128::from(infectious),
            )
        })?;
        let population = infected_pool.checked_add(removed).ok_or_else(|| {
            CompartmentCensusError::new(
                "population overflow",
                u128::from(infected_pool),
                u128::from(removed),
            )
        })?;
        Ok(Self {
            susceptible,
            infectious,
            removed,
            population,
        })
    }

    pub const fn population(&self) -> u64 {
        self.population
    }

    pub const fn susceptible(&self) -> u64 {
        self.susceptible
    }

    pub const fn infectious(&self) -> u64 {
        self.infectious
    }

    pub const fn removed(&self) -> u64 {
        self.removed
    }

    fn check_transfer_bounds(
        &self,
        newly_infectious: u64,
        newly_removed: u64,
    ) -> Result<(), CompartmentCensusError> {
        if newly_infectious > self.susceptible {
            return Err(CompartmentCensusError::new(
                "infectious transfer exceeds susceptible",
                u128::from(newly_infectious),
                u128::from(self.susceptible),
            ));
        }
        if newly_removed > self.infectious {
            return Err(CompartmentCensusError::new(
                "removal exceeds infectious",
                u128::from(newly_removed),
                u128::from(self.infectious),
            ));
        }
        Ok(())
    }

    fn compute_transferred_counts(
        &self,
        newly_infectious: u64,
        newly_removed: u64,
    ) -> Result<(u64, u64, u64), CompartmentCensusError> {
        let susceptible = self.susceptible.checked_sub(newly_infectious).ok_or_else(|| {
            CompartmentCensusError::new(
                "susceptible underflow",
                u128::from(self.susceptible),
                u128::from(newly_infectious),
            )
        })?;
        let retained = self.infectious.checked_sub(newly_removed).ok_or_else(|| {
            CompartmentCensusError::new(
                "infectious underflow",
                u128::from(self.infectious),
                u128::from(newly_removed),
            )
        })?;
        let infectious = retained.checked_add(newly_infectious).ok_or_else(|| {
            CompartmentCensusError::new(
                "infectious overflow",
                u128::from(retained),
                u128::from(newly_infectious),
            )
        })?;
        let removed = self.removed.checked_add(newly_removed).ok_or_else(|| {
            CompartmentCensusError::new(
                "removed overflow",
                u128::from(self.removed),
                u128::from(newly_removed),
            )
        })?;
        Ok((susceptible, infectious, removed))
    }

    /// Move `newly_infectious` out of susceptible and `newly_removed` out of infectious.
    pub fn try_transfer(
        &self,
        newly_infectious: u64,
        newly_removed: u64,
    ) -> Result<Self, CompartmentCensusError> {
        self.check_transfer_bounds(newly_infectious, newly_removed)?;
        let (susceptible, infectious, removed) =
            self.compute_transferred_counts(newly_infectious, newly_removed)?;
        let next = Self::try_new(susceptible, infectious, removed)?;
        if next.population != self.population {
            return Err(CompartmentCensusError::new(
                "population not conserved",
                u128::from(next.population),
                u128::from(self.population),
            ));
        }
        Ok(next)
    }
}

#[cfg(test)]
mod compartment_census_checks {
    use super::CompartmentCensus;

    #[test]
    fn transfer_preserves_population() {
        let census = CompartmentCensus::try_new(5, 2, 1);
        assert_eq!(census.as_ref().map(CompartmentCensus::population), Ok(8));
        let next = census.and_then(|census| census.try_transfer(2, 1));
        assert_eq!(next.as_ref().map(CompartmentCensus::population), Ok(8));
        assert_eq!(next.as_ref().map(CompartmentCensus::susceptible), Ok(3));
        assert_eq!(next.as_ref().map(CompartmentCensus::infectious), Ok(3));
        assert_eq!(next.as_ref().map(CompartmentCensus::removed), Ok(2));
    }

    #[test]
    fn transfer_refuses_an_excess_and_the_sum_refuses_overflow() {
        let census = CompartmentCensus::try_new(1, 1, 0);
        assert!(census.is_ok());
        assert_eq!(
            census
                .and_then(|census| census.try_transfer(2, 0))
                .map(|_| ())
                .map_err(|error| error.kind()),
            Err("infectious transfer exceeds susceptible")
        );
        assert_eq!(
            CompartmentCensus::try_new(u64::MAX, 1, 0).map(|_| ()).map_err(|error| error.kind()),
            Err("population overflow")
        );
    }
}

#[cfg(test)]
mod l4_boundary_tests_4678b1e1 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4678b1e1::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4678b1e1::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4678b1e1::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4678b1e1::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4678b1e1::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError4678b1e1::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError4678b1e1::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
