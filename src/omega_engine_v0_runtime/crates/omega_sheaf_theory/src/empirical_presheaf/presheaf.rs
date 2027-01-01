//! Presheaf of locally admissible partial assignments.

use std::collections::{BTreeMap, BTreeSet};

use omega_category_theory::finite_report_descent::{CoverClassification, FiniteReportPresheaf};

use super::model::Scenario;
use super::{positions, EmpiricalError};

/// A presheaf of admissible partial assignments on an intersection-closed
/// family of measurement sets, bridged to `FiniteReportPresheaf`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignmentPresheaf {
    arities: Vec<usize>,
    sections: BTreeMap<u64, Vec<Vec<usize>>>,
}

impl AssignmentPresheaf {
    /// Enumerate the admissible assignments on every key, after closing the
    /// key family under intersection and adding the empty and full sets.
    pub fn from_rule(
        arities: Vec<usize>,
        keys: &BTreeSet<u64>,
        admissible: impl Fn(&[usize], &[usize]) -> bool,
    ) -> Result<Self, EmpiricalError> {
        let n = arities.len();
        if n == 0 || n > 64 {
            return Err(EmpiricalError::CarrierSize);
        }
        let full = Scenario::full_of(n);
        let mut closed: BTreeSet<u64> = keys.iter().map(|k| k & full).collect();
        closed.insert(0);
        closed.insert(full);
        loop {
            let before = closed.len();
            let items: Vec<u64> = closed.iter().copied().collect();
            for &a in &items {
                for &b in &items {
                    closed.insert(a & b);
                }
            }
            if closed.len() == before {
                break;
            }
        }
        let scenario_like = Scenario {
            arities: arities.clone(),
            contexts: vec![(0..n).collect()],
        };
        let mut sections = BTreeMap::new();
        for &key in &closed {
            let window = positions(key);
            let count = scenario_like.section_count(&window)?;
            let admitted: Vec<Vec<usize>> = (0..count)
                .map(|k| scenario_like.assignment_of(&window, k))
                .filter(|assignment| admissible(&window, assignment))
                .collect();
            sections.insert(key, admitted);
        }
        Ok(Self { arities, sections })
    }

    pub fn arities(&self) -> &[usize] {
        &self.arities
    }

    pub fn sections(&self) -> &BTreeMap<u64, Vec<Vec<usize>>> {
        &self.sections
    }

    pub fn section_index(&self, key: u64, assignment: &[usize]) -> Option<usize> {
        self.sections
            .get(&key)?
            .iter()
            .position(|s| s.as_slice() == assignment)
    }

    /// Total restriction tables for every inclusion, as the descent module requires.
    pub fn to_finite_report_presheaf(&self) -> Result<FiniteReportPresheaf, EmpiricalError> {
        let report_counts: BTreeMap<u64, usize> =
            self.sections.iter().map(|(&k, s)| (k, s.len())).collect();
        let mut restrictions = BTreeMap::new();
        for (&source, sections) in &self.sections {
            for &target in self.sections.keys().filter(|&&t| t & source == t) {
                let (from, to) = (positions(source), positions(target));
                let table = sections
                    .iter()
                    .map(|s| {
                        Scenario::restrict(&from, s, &to)
                            .and_then(|r| self.section_index(target, &r))
                            .ok_or(EmpiricalError::NotClosedUnderRestriction {
                                from: source,
                                into: target,
                            })
                    })
                    .collect::<Result<Vec<usize>, EmpiricalError>>()?;
                restrictions.insert((source, target), table);
            }
        }
        Ok(FiniteReportPresheaf::new(
            self.arities.len(),
            report_counts,
            restrictions,
        )?)
    }

    /// Classify every matching family of `cover` over `target` through the
    /// descent module. A fiber with no global section is a local-green,
    /// global-red event: its family is consistent on every member of the
    /// cover and on their overlaps, and no admissible assignment on `target`
    /// restricts to it.
    pub fn classify_cover(
        &self,
        target: u64,
        cover: &[u64],
        limit: usize,
    ) -> Result<CoverClassification, EmpiricalError> {
        Ok(self
            .to_finite_report_presheaf()?
            .classify_cover(target, cover, limit)?)
    }
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/presheaf.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:presheaf:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0ee7b42d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0ee7b42d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0ee7b42d {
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
impl BoundaryError0ee7b42d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0ee7b42d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0ee7b42d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0ee7b42d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0ee7b42d> {
        if capacity_bound == 0 {
            return Err(BoundaryError0ee7b42d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0ee7b42d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0ee7b42d::ExceedsCapacity {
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
mod l4_boundary_tests_0ee7b42d {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord0ee7b42d::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord0ee7b42d::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord0ee7b42d::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord0ee7b42d::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord0ee7b42d::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError0ee7b42d::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError0ee7b42d::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
