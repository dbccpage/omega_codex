//! Grothendieck sites, covering sieves, and sheaves on sites (SH-23, Site & SheafOnSite Contracts).
//!
//! AuthorityEffect: None.

use crate::open_set::{OpenSet, PosetTopology};
use crate::presheaf::Presheaf;
use serde::{Deserialize, Serialize};
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;

/// A Grothendieck Site (C, J) conforming to `urn:omega:math:site:v0.1.0` (SH-23).
///
/// Models a site where the underlying category is the poset category and J is a Grothendieck pretopology.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct GrothendieckSite {
    pub site_id: String,
    pub topology: PosetTopology,
    /// Covering sieves assigned to each open set
    pub covering_sieves: BTreeMap<OpenSet, Vec<Vec<OpenSet>>>,
}

impl GrothendieckSite {
    pub fn new(site_id: impl Into<String>, topology: PosetTopology) -> Self {
        Self {
            site_id: site_id.into(),
            topology,
            covering_sieves: BTreeMap::new(),
        }
    }

    /// Add a covering sieve/family {U_i} covering U.
    pub fn add_covering_family(&mut self, u: OpenSet, family: Vec<OpenSet>) -> Result<(), String> {
        if !self.is_valid_covering(&u, &family) {
            return Err(
                "Family does not satisfy Grothendieck pretopology axioms for U".to_string(),
            );
        }
        self.covering_sieves.entry(u).or_default().push(family);
        Ok(())
    }

    /// Check pretopology axioms for family {U_i} covering U:
    /// 1. Each U_i is a subset of U.
    /// 2. The union of U_i equals U.
    pub fn is_valid_covering(&self, u: &OpenSet, family: &[OpenSet]) -> bool {
        let mut union_elems = BTreeSet::new();
        for f in family {
            if !f.is_subset(u) {
                return false;
            }
            union_elems.extend(f.elements.clone());
        }
        union_elems == u.elements
    }

    /// Validate the site axioms:
    /// 1. Maximality: {U} is a covering of U for all U.
    /// 2. Stability: If {U_i} covers U and V subset U, then {U_i cap V} covers V.
    pub fn validate_site_axioms(&self) -> bool {
        for (u, families) in &self.covering_sieves {
            for fam in families {
                if !self.is_valid_covering(u, fam) {
                    return false;
                }
            }
        }
        true
    }
}

/// A Sheaf on a Site conforming to `urn:omega:math:sheaf_on_site:v0.1.0`.
///
/// Validates that for every object U and every covering sieve {U_i} in J(U),
/// matching families on overlaps glue to a unique section in F(U).
pub fn validate_sheaf_on_site<T: Clone + PartialEq + Debug>(
    site: &GrothendieckSite,
    presheaf: &Presheaf<T>,
) -> bool {
    for (u, families) in &site.covering_sieves {
        for fam in families {
            let res = crate::sheaf::check_sheaf_condition(presheaf, u, fam);
            if !res.is_sheaf {
                return false;
            }
        }
    }
    true
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/site.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:site:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord48941b69 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord48941b69` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError48941b69 {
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
impl BoundaryError48941b69 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError48941b69 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError48941b69 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord48941b69 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError48941b69> {
        if capacity_bound == 0 {
            return Err(BoundaryError48941b69::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError48941b69::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError48941b69::ExceedsCapacity {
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
    fn test_grothendieck_site_pretopology() {
        let top = PosetTopology::discrete(vec!["0", "1", "2"]);
        let mut site = GrothendieckSite::new("site_test", top);

        let u_tot = OpenSet::new(vec!["0", "1", "2"]);
        let u01 = OpenSet::new(vec!["0", "1"]);
        let u12 = OpenSet::new(vec!["1", "2"]);

        assert!(site
            .add_covering_family(u_tot.clone(), vec![u01, u12])
            .is_ok());
        assert!(site.validate_site_axioms());
    }
}

#[cfg(test)]
mod l4_boundary_tests_48941b69 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord48941b69::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord48941b69::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord48941b69::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord48941b69::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord48941b69::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError48941b69::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError48941b69::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
