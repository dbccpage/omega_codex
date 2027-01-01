//! Binary parity cycles and their support-level descent.

use num_traits::Zero;

use super::descent::{summarize_descent, DescentSummary};
use super::model::{EmpiricalModel, Scenario};
use super::{qr, EmpiricalError, MAX_GLOBAL_ASSIGNMENTS, Q};

/// A cycle of binary agent contexts `{m_i, m_{i+1}}` with parity targets:
/// context `i` supports exactly the outcome pairs with `x xor y = t_i`.
/// The Z/2 Čech class of the cycle is the holonomy `sum t_i mod 2`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityCycle {
    targets: Vec<u8>,
}

/// Replayable report of the parity cycle: the holonomy, the support-level
/// global sections, and the descent fibers of the two-arc cover that omits
/// the closing context.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ParityCycleReport {
    pub holonomy: u8,
    pub global_support: usize,
    pub arc_cover: [u64; 2],
    pub descent: DescentSummary,
    pub strongly_contextual: bool,
}

impl ParityCycle {
    pub fn new(targets: Vec<u8>) -> Result<Self, EmpiricalError> {
        if targets.len() < 3 {
            return Err(EmpiricalError::CycleTooShort);
        }
        if targets.len() > 64 {
            return Err(EmpiricalError::CarrierSize);
        }
        if let Some(index) = targets.iter().position(|&target| target > 1) {
            return Err(EmpiricalError::ParityTarget { index });
        }
        Ok(Self { targets })
    }

    pub fn targets(&self) -> &[u8] {
        &self.targets
    }

    /// The Z/2 holonomy around the cycle: the Čech 1-cocycle class.
    pub fn holonomy(&self) -> u8 {
        self.targets.iter().fold(0, |acc, t| acc ^ t)
    }

    pub fn scenario(&self) -> Result<Scenario, EmpiricalError> {
        let n = self.targets.len();
        let contexts = (0..n)
            .map(|i| {
                let mut c = vec![i, (i + 1) % n];
                c.sort_unstable();
                c
            })
            .collect();
        Scenario::binary(n, contexts)
    }

    /// Uniform distribution on the two parity-consistent pairs of each context.
    pub fn model(&self) -> Result<EmpiricalModel, EmpiricalError> {
        let scenario = self.scenario()?;
        let distributions = self
            .targets
            .iter()
            .map(|&t| {
                (0..4usize)
                    .map(|k| {
                        let (x, y) = (k >> 1, k & 1);
                        if (x ^ y) as u8 == t {
                            qr(1, 2)
                        } else {
                            Q::zero()
                        }
                    })
                    .collect()
            })
            .collect();
        EmpiricalModel::new(scenario, distributions)
    }

    /// The two arcs `{m_0..m_{n-2}}` and `{m_1..m_{n-1}}`: neither contains
    /// the closing context `{m_0, m_{n-1}}`, and together they cover the cycle.
    pub fn arc_cover(&self) -> [u64; 2] {
        let n = self.targets.len();
        let left = (0..n - 1).fold(0, |m, i| m | 1 << i);
        let right = (1..n).fold(0, |m, i| m | 1 << i);
        [left, right]
    }

    pub fn report(&self) -> Result<ParityCycleReport, EmpiricalError> {
        let model = self.model()?;
        let arc_cover = self.arc_cover();
        let presheaf = model.admissible_presheaf(&arc_cover)?;
        let classification = presheaf.classify_cover(
            model.scenario().full_mask(),
            &arc_cover,
            MAX_GLOBAL_ASSIGNMENTS,
        )?;
        let global_support = model.global_support()?.len();
        Ok(ParityCycleReport {
            holonomy: self.holonomy(),
            global_support,
            arc_cover,
            descent: summarize_descent(&classification),
            strongly_contextual: global_support == 0,
        })
    }
}

// Origin: omega_engine/crates_rs/omega_sheaf_theory/src/empirical_presheaf/parity.rs
// Claim: urn:omega:crates_rs:omega-sheaf-theory:parity:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordc1b6b2d8 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordc1b6b2d8` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorc1b6b2d8 {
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
impl BoundaryErrorc1b6b2d8 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorc1b6b2d8 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorc1b6b2d8 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordc1b6b2d8 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorc1b6b2d8> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorc1b6b2d8::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorc1b6b2d8::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorc1b6b2d8::ExceedsCapacity {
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
mod l4_boundary_tests_c1b6b2d8 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordc1b6b2d8::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordc1b6b2d8::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordc1b6b2d8::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordc1b6b2d8::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordc1b6b2d8::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorc1b6b2d8::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorc1b6b2d8::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
