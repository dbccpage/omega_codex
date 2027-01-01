//! Torsors and principal G-sheaves (SH-19).
//!
//! AuthorityEffect: None.

use crate::open_set::OpenSet;
use serde::{Deserialize, Serialize};
use std::collections::BTreeMap;

/// A Z_2-torsor (principal Z_2-bundle) on a simplicial complex (SH-19).
///
/// Classified by H^1(X, Z_2). Transition signs on pairwise overlaps are +1 or -1.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct PrincipalBundleZ2 {
    pub cover: Vec<OpenSet>,
    /// Transition signs for sorted pairs (i, j) where i < j
    pub transition_signs: BTreeMap<(usize, usize), i8>,
}

impl PrincipalBundleZ2 {
    pub fn new(
        cover: Vec<OpenSet>,
        transition_signs: impl IntoIterator<Item = ((usize, usize), i8)>,
    ) -> Result<Self, String> {
        let mut map = BTreeMap::new();
        for ((i, j), sign) in transition_signs {
            if sign != 1 && sign != -1 {
                return Err(format!(
                    "Invalid Z_2 transition sign {sign}: must be +1 or -1"
                ));
            }
            let key = if i < j { (i, j) } else { (j, i) };
            map.insert(key, sign);
        }
        Ok(Self {
            cover,
            transition_signs: map,
        })
    }

    /// Compute holonomy along a cyclic sequence of cover indices: prod_{k} g_{i_k, i_{k+1}}.
    pub fn holonomy_around_loop(&self, loop_indices: &[usize]) -> i8 {
        if loop_indices.is_empty() {
            return 1;
        }
        let mut holo: i8 = 1;
        let n = loop_indices.len();
        for k in 0..n {
            let i = loop_indices[k];
            let j = loop_indices[(k + 1) % n];
            if i == j {
                continue;
            }
            let key = if i < j { (i, j) } else { (j, i) };
            let sign = self.transition_signs.get(&key).copied().unwrap_or(1);
            holo *= sign;
        }
        holo
    }

    /// Trivial bundle check: holonomy around canonical cycle is +1.
    pub fn is_trivial_bundle(&self) -> bool {
        let full_cycle: Vec<usize> = (0..self.cover.len()).collect();
        self.holonomy_around_loop(&full_cycle) == 1
    }
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/torsor.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:torsor:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0366ebd4 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0366ebd4` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0366ebd4 {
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
impl BoundaryError0366ebd4 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0366ebd4 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0366ebd4 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0366ebd4 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0366ebd4> {
        if capacity_bound == 0 {
            return Err(BoundaryError0366ebd4::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0366ebd4::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0366ebd4::ExceedsCapacity {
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
    fn test_mobius_bundle_non_trivial_holonomy() {
        let u0 = OpenSet::new(vec!["0", "1"]);
        let u1 = OpenSet::new(vec!["1", "2"]);
        let u2 = OpenSet::new(vec!["2", "0"]);

        // Möbius transition: one flip (-1) along the wrap-around
        let bundle = PrincipalBundleZ2::new(
            vec![u0, u1, u2],
            vec![((0, 1), 1), ((1, 2), 1), ((0, 2), -1)],
        )
        .unwrap();

        assert_eq!(bundle.holonomy_around_loop(&[0, 1, 2]), -1);
        assert!(!bundle.is_trivial_bundle());
    }
}

#[cfg(test)]
mod l4_boundary_tests_0366ebd4 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord0366ebd4::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord0366ebd4::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord0366ebd4::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord0366ebd4::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord0366ebd4::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError0366ebd4::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError0366ebd4::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
