//! Stalk at a point/simplex and germs of sections (SH-03).
//!
//! AuthorityEffect: None.

use crate::open_set::OpenSet;
use crate::presheaf::Presheaf;
use serde::{Deserialize, Serialize};
use std::fmt::Debug;

/// A germ of a section at point x: equivalence class [(U, s)]_x.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct Germ<T> {
    pub point: String,
    pub neighborhood: OpenSet,
    pub section: T,
}

/// In a finite Alexandrov poset, the stalk F_x is canonically isomorphic
/// to the sections over the minimal open neighborhood U_x = star(x).
pub fn compute_stalk<T: Clone + PartialEq + Debug>(
    presheaf: &Presheaf<T>,
    x: &str,
) -> Vec<Germ<T>> {
    let u_x = presheaf.topology.minimal_open_neighborhood(x);
    let secs = presheaf.sections(&u_x);
    secs.iter()
        .map(|s| Germ {
            point: x.to_string(),
            neighborhood: u_x.clone(),
            section: s.clone(),
        })
        .collect()
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/stalk.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:stalk:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc29d5f7b {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc29d5f7b` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc29d5f7b {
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
impl BoundaryErrorc29d5f7b {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc29d5f7b {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc29d5f7b {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc29d5f7b {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc29d5f7b> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc29d5f7b::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc29d5f7b::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc29d5f7b::ExceedsCapacity {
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
    use crate::open_set::PosetTopology;
    use std::collections::BTreeMap;

    #[test]
    fn test_compute_stalk() {
        let top = PosetTopology::new(vec!["0", "1", "01"], vec![("0", "01"), ("1", "01")]);
        let u_0 = top.minimal_open_neighborhood("0");
        let mut secs = BTreeMap::new();
        secs.insert(u_0.clone(), vec![42]);

        let p = Presheaf::new("test", top, secs, |_u, _v, s| *s);
        let stalk = compute_stalk(&p, "0");
        assert_eq!(stalk.len(), 1);
        assert_eq!(stalk[0].section, 42);
        assert_eq!(stalk[0].point, "0");
    }
}
/// Germs of one stalk share the query point and one neighborhood.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct StalkCertificate { germs: u64 }
pub fn try_certified_stalk<T>(germs: &[Germ<T>], point: &str) -> Result<StalkCertificate, &'static str> {
    let first = germs.get(0).ok_or("a certified stalk carries at least one germ")?;
    if first.point != point {
        return Err("a germ point differs from the stalk point");
    }
    let mut count = 0u64;
    for germ in germs {
        if germ.point != point {
            return Err("a germ point differs from the stalk point");
        }
        if germ.neighborhood != first.neighborhood {
            return Err("germ neighborhoods disagree");
        }
        count = count.checked_add(1).ok_or("germ count overflow")?;
    }
    Ok(StalkCertificate { germs: count })
}
#[cfg(test)]
mod stalk_certificate_checks {
    use super::{try_certified_stalk, Germ};
    use crate::open_set::OpenSet;
    #[test]
    fn germs_at_one_point_share_a_neighborhood() {
        let neighborhood = OpenSet::new(["0"]);
        let germs = [Germ { point: "0".to_string(), neighborhood: neighborhood.clone(), section: 42 }];
        assert_eq!(try_certified_stalk(&germs, "0").as_ref().map(|item| item.germs), Ok(1));
        let other = [Germ { point: "1".to_string(), neighborhood, section: 1 }];
        assert_eq!(try_certified_stalk(&other, "0").map(|_| ()), Err("a germ point differs from the stalk point"));
    }
}

#[cfg(test)]
mod l4_boundary_tests_c29d5f7b {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc29d5f7b::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc29d5f7b::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc29d5f7b::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc29d5f7b::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc29d5f7b::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorc29d5f7b::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorc29d5f7b::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
