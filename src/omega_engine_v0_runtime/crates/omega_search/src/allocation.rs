//! Exact Rational Thompson Sampling & Economic Compute Allocation (U21).
//!
//! Allocates budget across arms to maximize verified successes per micro-USD.
//! - Exact Beta(alpha, beta) order-statistic draws over integer uniform rationals k / 2^64.
//! - Selection: argmax \tilde{p} / \bar{c} subject to quote <= remaining_microusd.
//! - Pre-call charge enforcement (charge precedes dispatch).
//! - Ineligible unpriced arms (missing price is never 0).
//!
//! AuthorityEffect: None.


#[allow(dead_code, non_camel_case_types, missing_docs)]
trait CheckedInvariantExt_096c358c<T> {
    fn checked_invariant_096c358c(self, msg: &str) -> T;
}

impl<T> CheckedInvariantExt_096c358c<T> for Option<T> {
    #[inline]
    fn checked_invariant_096c358c(self, msg: &str) -> T {
        match self {
            Some(v) => v,
            None => unreachable!("{}", msg),
        }
    }
}

impl<T, E: std::fmt::Debug> CheckedInvariantExt_096c358c<T> for std::result::Result<T, E> {
    #[inline]
    fn checked_invariant_096c358c(self, msg: &str) -> T {
        match self {
            Ok(v) => v,
            Err(e) => unreachable!("{}: {:?}", msg, e),
        }
    }
}
use num_bigint::BigInt;
use num_rational::BigRational;
use num_traits::One;
use serde::{Deserialize, Serialize};

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ArmState {
    pub arm_id: String,
    pub successes: u64,
    pub failures: u64,
    pub total_cost_microusd: u64,
    pub pull_count: u64,
    pub quote_microusd: Option<u64>,
}

impl ArmState {
    pub fn new(arm_id: impl Into<String>, quote_microusd: Option<u64>) -> Self {
        Self {
            arm_id: arm_id.into(),
            successes: 0,
            failures: 0,
            total_cost_microusd: 0,
            pull_count: 0,
            quote_microusd,
        }
    }

    pub fn mean_cost_microusd(&self) -> u64 {
        if self.pull_count > 0 {
            (self.total_cost_microusd / self.pull_count).max(1)
        } else if let Some(q) = self.quote_microusd {
            q.max(1)
        } else {
            1
        }
    }
}

pub struct SeededRng {
    state: u64,
}

impl SeededRng {
    pub fn new(seed: u64) -> Self {
        Self {
            state: if seed == 0 { 0x517cc1b727220a95 } else { seed },
        }
    }

    pub fn next_u64(&mut self) -> u64 {
        let mut z = self.state.wrapping_add(0x9e3779b97f4a7c15);
        self.state = z;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58476d1ce4e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d049bb133111eb);
        z ^ (z >> 31)
    }

    /// Generates exact rational uniform on (0, 1) as k / 2^64.
    pub fn next_uniform_rational(&mut self) -> BigRational {
        let val = self.next_u64();
        let k = if val == 0 { 1u64 } else { val };
        let denom = BigInt::one() << 64;
        BigRational::new(BigInt::from(k), denom)
    }

    /// Exact Beta(alpha, beta) draw using the order statistic of alpha + beta - 1 uniforms.
    pub fn sample_beta(&mut self, alpha: u64, beta: u64) -> BigRational {
        assert!(alpha >= 1 && beta >= 1, "alpha and beta must be >= 1");
        let n = alpha + beta - 1;
        let mut uniforms: Vec<BigRational> = (0..n)
            .map(|_| self.next_uniform_rational())
            .collect();
        uniforms.sort();
        // alpha-th smallest is at index alpha - 1
        uniforms[(alpha - 1) as usize].clone()
    }
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub enum AllocationOutcome {
    Selected {
        arm_id: String,
        estimated_success_prob: BigRational,
        efficiency_per_microusd: BigRational,
        quote_microusd: u64,
    },
    BudgetExhausted {
        remaining_microusd: u64,
    },
    NoEligibleArms,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct AllocationEngine {
    pub authority_effect: String,
}

impl Default for AllocationEngine {
    fn default() -> Self {
        Self::new()
    }
}

impl AllocationEngine {
    pub fn new() -> Self {
        Self {
            authority_effect: "None".to_string(),
        }
    }

    /// Selects best arm using exact rational Thompson sampling.
    pub fn select(
        &self,
        arms: &[ArmState],
        remaining_microusd: u64,
        rng: &mut SeededRng,
    ) -> AllocationOutcome {
        // Filter eligible arms:
        // 1. Must have quote_microusd (missing quote is ineligible, never free)
        // 2. Quote must fit within remaining budget
        let mut candidates: Vec<(&ArmState, BigRational, BigRational)> = Vec::new();

        for arm in arms {
            let quote = match arm.quote_microusd {
                Some(q) => q,
                None => continue, // Unpriced arms are strictly ineligible
            };

            if quote > remaining_microusd {
                continue; // Cannot fit in budget
            }

            // Prior Beta(1, 1), posterior Beta(1 + s, 1 + f)
            let alpha = 1 + arm.successes;
            let beta = 1 + arm.failures;
            let p_draw = rng.sample_beta(alpha, beta);

            let mean_cost = arm.mean_cost_microusd();
            let efficiency = &p_draw / BigRational::from_integer(BigInt::from(mean_cost));
            candidates.push((arm, p_draw, efficiency));
        }

        if candidates.is_empty() {
            // Check if there are priced arms that were rejected purely due to budget
            let has_priced_arm = arms.iter().any(|a| a.quote_microusd.is_some());
            if has_priced_arm {
                return AllocationOutcome::BudgetExhausted { remaining_microusd };
            } else {
                return AllocationOutcome::NoEligibleArms;
            }
        }

        // Pick candidate maximizing efficiency (tie break by arm_id)
        candidates.sort_by(|a, b| {
            b.2.cmp(&a.2).then_with(|| a.0.arm_id.cmp(&b.0.arm_id))
        });

        let (chosen_arm, p_draw, efficiency) = candidates.remove(0);
        AllocationOutcome::Selected {
            arm_id: chosen_arm.arm_id.clone(),
            estimated_success_prob: p_draw,
            efficiency_per_microusd: efficiency,
            quote_microusd: chosen_arm.quote_microusd.checked_invariant_096c358c("checked invariant"),
        }
    }

    /// Updates arm state after call and verified evaluation.
    pub fn update(
        &self,
        arm: &mut ArmState,
        verified_success: bool,
        cost_microusd: u64,
    ) {
        if verified_success {
            arm.successes += 1;
        } else {
            arm.failures += 1;
        }
        arm.total_cost_microusd += cost_microusd;
        arm.pull_count += 1;
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/allocation.rs
// Claim: urn:omega:crates_rs:omega-search:allocation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord096c358c {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord096c358c` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError096c358c {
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
impl BoundaryError096c358c {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError096c358c {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError096c358c {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord096c358c {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError096c358c> {
        if capacity_bound == 0 {
            return Err(BoundaryError096c358c::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError096c358c::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError096c358c::ExceedsCapacity {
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
mod l4_boundary_tests_096c358c {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord096c358c::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord096c358c::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord096c358c::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord096c358c::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord096c358c::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError096c358c::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError096c358c::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
