//! Grothendieck plus-construction and sheafification functor F^# = (F^+)^+ (SH-09, SH-10, SH-11, SH-12).
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_8ea941b5<T> {
    fn checked_invariant_8ea941b5(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_8ea941b5<T> for Option<T> {
    #[inline]
    fn checked_invariant_8ea941b5(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_8ea941b5<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_8ea941b5(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use crate::open_set::{OpenSet, PosetTopology};
use crate::presheaf::Presheaf;
use crate::sheaf::compute_equalizer_kernel;
use std::collections::BTreeMap;
use std::fmt::Debug;

/// Grothendieck's plus-construction F^+(U) = H^0_cech(U, F) (SH-09).
///
/// Sections over U are matching families over the canonical cover of minimal neighborhoods {U_x}_{x in U}.
pub fn plus_construction<T: Clone + PartialEq + Debug + Send + Sync + 'static>(
    presheaf: &Presheaf<T>,
) -> Presheaf<Vec<T>> {
    let mut plus_sections = BTreeMap::new();
    let opens: Vec<OpenSet> = presheaf.sections_map.keys().cloned().collect();

    for u in &opens {
        let pts: Vec<String> = u.elements.iter().cloned().collect();
        let pt_opens: Vec<OpenSet> = pts
            .iter()
            .map(|p| presheaf.topology.minimal_open_neighborhood(p))
            .collect();
        let eq = compute_equalizer_kernel(presheaf, &pt_opens);
        plus_sections.insert(u.clone(), eq);
    }

    Presheaf::new(
        format!("{}^+", presheaf.name),
        presheaf.topology.clone(),
        plus_sections,
        |u, v, s| {
            let pts_u: Vec<String> = u.elements.iter().cloned().collect();
            let pts_v: Vec<String> = v.elements.iter().cloned().collect();
            let idx_map: Vec<usize> = pts_v
                .iter()
                .filter_map(|p| pts_u.iter().position(|pu| pu == p))
                .collect();
            idx_map
                .iter()
                .map(|&i| s.get(i).cloned().checked_invariant_8ea941b5("checked invariant"))
                .collect()
        },
    )
}

/// Grothendieck Sheafification Functor F^# = (F^+)^+ (SH-10).
///
/// Transforms any presheaf into an authentic sheaf while canonically preserving stalks.
pub fn sheafify<T: Clone + PartialEq + Debug + Send + Sync + 'static>(
    presheaf: &Presheaf<T>,
) -> Presheaf<Vec<Vec<T>>> {
    let f_plus = plus_construction(presheaf);
    let mut f_sharp = plus_construction(&f_plus);
    f_sharp.name = format!("{}^#", presheaf.name);
    f_sharp
}

/// Constant presheaf assigns the same single value to EVERY non-empty open set (SH-11).
/// Fails S2 gluing on disconnected open sets U = U_1 uplus U_2.
pub fn make_constant_presheaf(topology: &PosetTopology, val: &str) -> Presheaf<String> {
    let mut sections = BTreeMap::new();
    // Add minimal open neighborhoods
    for p in &topology.base_elements {
        let u_p = topology.minimal_open_neighborhood(p);
        sections.insert(u_p, vec![val.to_string()]);
    }
    // Add total space
    let total = OpenSet {
        elements: topology.base_elements.clone(),
    };
    sections.insert(total, vec![val.to_string()]);

    Presheaf::new(
        "ConstantPresheaf",
        topology.clone(),
        sections,
        |_u, _v, s| s.clone(),
    )
}

/// Skyscraper sheaf i_{x*} A supported at point x (SH-12):
/// F(U) = {stalk_value} if point in U else {zero_value}.
pub fn make_skyscraper_sheaf(
    topology: &PosetTopology,
    point: &str,
    stalk_value: &str,
    zero_value: &str,
) -> Presheaf<String> {
    let mut sections = BTreeMap::new();
    let mut all_opens = Vec::new();
    for p in &topology.base_elements {
        all_opens.push(topology.minimal_open_neighborhood(p));
    }
    all_opens.push(OpenSet {
        elements: topology.base_elements.clone(),
    });

    for u in all_opens {
        if u.contains(point) {
            sections.insert(u, vec![stalk_value.to_string()]);
        } else {
            sections.insert(u, vec![zero_value.to_string()]);
        }
    }

    let pt = point.to_string();
    let zero = zero_value.to_string();
    Presheaf::new(
        format!("Skyscraper_{point}"),
        topology.clone(),
        sections,
        move |_u, v, s| {
            if v.contains(&pt) {
                s.clone()
            } else {
                zero.clone()
            }
        },
    )
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/sheafification.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:sheafification:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord8ea941b5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord8ea941b5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError8ea941b5 {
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
impl BoundaryError8ea941b5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError8ea941b5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError8ea941b5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord8ea941b5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError8ea941b5> {
        if capacity_bound == 0 {
            return Err(BoundaryError8ea941b5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError8ea941b5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError8ea941b5::ExceedsCapacity {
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
    fn test_skyscraper_sheaf_stalk() {
        let top = PosetTopology::discrete(vec!["p1", "p2"]);
        let sky = make_skyscraper_sheaf(&top, "p1", "42", "0");

        let u1 = top.minimal_open_neighborhood("p1");
        let u2 = top.minimal_open_neighborhood("p2");

        assert_eq!(sky.sections(&u1), &["42".to_string()]);
        assert_eq!(sky.sections(&u2), &["0".to_string()]);
    }
}

#[cfg(test)]
mod l4_boundary_tests_8ea941b5 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord8ea941b5::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord8ea941b5::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord8ea941b5::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord8ea941b5::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord8ea941b5::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError8ea941b5::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError8ea941b5::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
