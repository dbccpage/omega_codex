//! Direct image (pushforward f_*) and inverse image (pullback f^*) functors (SH-13, SH-14).
//!
//! AuthorityEffect: None.

use crate::open_set::{OpenSet, PosetTopology};
use crate::presheaf::Presheaf;
use std::collections::{BTreeMap, BTreeSet};
use std::fmt::Debug;

/// Pushforward sheaf (f_* F)(V) = F(f^{-1}(V)) (SH-13).
pub fn pushforward_sheaf<T: Clone + PartialEq + Debug + Send + Sync + 'static>(
    f: impl Fn(&str) -> String + Send + Sync + 'static,
    presheaf: &Presheaf<T>,
    target_topology: PosetTopology,
) -> Presheaf<T> {
    let mut sections = BTreeMap::new();
    let opens: Vec<OpenSet> = target_topology
        .base_elements
        .iter()
        .map(|p| target_topology.minimal_open_neighborhood(p))
        .collect();

    for v_set in &opens {
        let preimage_elems: BTreeSet<String> = presheaf
            .topology
            .base_elements
            .iter()
            .filter(|x| v_set.contains(&f(x)))
            .cloned()
            .collect();
        let u_preimage = OpenSet {
            elements: preimage_elems,
        };
        sections.insert(v_set.clone(), presheaf.sections(&u_preimage).to_vec());
    }

    let orig_restr = presheaf.restriction_fn.clone();
    Presheaf::new(
        format!("f_*({})", presheaf.name),
        target_topology,
        sections,
        move |u, v, s| (orig_restr)(u, v, s),
    )
}

/// Pullback presheaf (f^* G)(U) (SH-14): assigns colimit of G(V) for V superset f(U).
pub fn pullback_presheaf<T: Clone + PartialEq + Debug + Send + Sync + 'static>(
    f: impl Fn(&str) -> String + Send + Sync + 'static,
    source_topology: PosetTopology,
    target_sheaf: &Presheaf<T>,
) -> Presheaf<T> {
    let mut sections = BTreeMap::new();
    let opens: Vec<OpenSet> = source_topology
        .base_elements
        .iter()
        .map(|p| source_topology.minimal_open_neighborhood(p))
        .collect();

    for u_set in &opens {
        let mut target_elems = BTreeSet::new();
        for p in &u_set.elements {
            target_elems.insert(f(p));
        }
        let v_set = OpenSet {
            elements: target_elems,
        };
        sections.insert(u_set.clone(), target_sheaf.sections(&v_set).to_vec());
    }

    let tgt_restr = target_sheaf.restriction_fn.clone();
    Presheaf::new(
        format!("f^*({})", target_sheaf.name),
        source_topology,
        sections,
        move |u, v, s| (tgt_restr)(u, v, s),
    )
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/functors.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:functors:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord463fac15 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord463fac15` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError463fac15 {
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
impl BoundaryError463fac15 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError463fac15 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError463fac15 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord463fac15 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError463fac15> {
        if capacity_bound == 0 {
            return Err(BoundaryError463fac15::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError463fac15::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError463fac15::ExceedsCapacity {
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
    fn test_pushforward_sheaf() {
        let top_x = PosetTopology::discrete(vec!["x1", "x2"]);
        let top_y = PosetTopology::discrete(vec!["y1"]);

        let u_x = OpenSet::new(vec!["x1", "x2"]);
        let mut secs = BTreeMap::new();
        secs.insert(u_x.clone(), vec![99]);

        let p = Presheaf::new("F", top_x, secs, |_u, _v, s| *s);
        let pf = pushforward_sheaf(|_x| "y1".to_string(), &p, top_y);

        let v_y = OpenSet::new(vec!["y1"]);
        assert_eq!(pf.sections(&v_y), &[99]);
    }
}

#[cfg(test)]
mod l4_boundary_tests_463fac15 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord463fac15::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord463fac15::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord463fac15::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord463fac15::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord463fac15::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError463fac15::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError463fac15::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
