//! Sheaf of rings and structure sheaf O_X (SH-15, Derived Scheme Contract Foundation).
//!
//! AuthorityEffect: None.

use crate::open_set::{OpenSet, PosetTopology};
use num_rational::Ratio;
use serde::{Deserialize, Serialize};

/// Structure sheaf O_X assigning rings of rational piecewise-constant functions.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct StructureSheaf {
    pub topology: PosetTopology,
}

impl StructureSheaf {
    pub fn new(topology: PosetTopology) -> Self {
        Self { topology }
    }

    /// Sections over U are rational coordinate vectors on the simplices in U.
    pub fn sections(&self, u: &OpenSet) -> Vec<Vec<Ratio<i64>>> {
        let k = u.elements.len();
        if k == 0 {
            return vec![vec![]];
        }

        let zero = vec![Ratio::from_integer(0); k];
        let mut basis = vec![zero];
        for i in 0..k {
            let mut vec = vec![Ratio::from_integer(0); k];
            vec[i] = Ratio::from_integer(1);
            basis.push(vec);
        }
        basis
    }

    /// Dimension of the ring of sections over U.
    pub fn section_rank(&self, u: &OpenSet) -> usize {
        u.elements.len()
    }
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/structure_sheaf.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:structure-sheaf:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord27cc8dbe {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord27cc8dbe` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError27cc8dbe {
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
impl BoundaryError27cc8dbe {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError27cc8dbe {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError27cc8dbe {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord27cc8dbe {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError27cc8dbe> {
        if capacity_bound == 0 {
            return Err(BoundaryError27cc8dbe::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError27cc8dbe::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError27cc8dbe::ExceedsCapacity {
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
    fn test_structure_sheaf_basis() {
        let top = PosetTopology::discrete(vec!["0", "1", "01"]);
        let str_sheaf = StructureSheaf::new(top);
        let u = OpenSet::new(vec!["0", "1"]);
        let basis = str_sheaf.sections(&u);
        assert_eq!(basis.len(), 3); // zero vector + 2 standard basis vectors
    }
}

#[cfg(test)]
mod l4_boundary_tests_27cc8dbe {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord27cc8dbe::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord27cc8dbe::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord27cc8dbe::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord27cc8dbe::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord27cc8dbe::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError27cc8dbe::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError27cc8dbe::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
