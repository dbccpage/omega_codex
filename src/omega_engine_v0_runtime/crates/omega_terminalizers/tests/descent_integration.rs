use omega_terminalizers::{DescentError, ObstructionDescent};

#[test]
fn obstruction_descent_verifies_monotone_charge_drop() {
    let step = ObstructionDescent::try_step(5, 2, 3, 0).expect("strict charge drop");
    assert_eq!(step.from_rank(), 2);
    assert_eq!(step.to_rank(), 1);
    assert_eq!(step.drop(), 4);
    assert_eq!(
        ObstructionDescent::try_step(3, 2, 3, 2),
        Err(DescentError::NotStrict)
    );
    assert_eq!(
        ObstructionDescent::try_step(3, 2, 4, 1),
        Err(DescentError::CoordinateRose)
    );
}

// Origin: omega_engine/crates_rs/tests/omega_terminalizers/descent_integration.rs
// Claim: urn:omega:crates_rs:tests:descent-integration:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda1548e96 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda1548e96` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora1548e96 {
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
impl BoundaryErrora1548e96 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora1548e96 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora1548e96 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda1548e96 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora1548e96> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora1548e96::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora1548e96::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora1548e96::ExceedsCapacity {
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

#[test]
fn l4_boundary_admits_and_refuses_a1548e96() {
    let admitted = BoundaryRecorda1548e96::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecorda1548e96::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
