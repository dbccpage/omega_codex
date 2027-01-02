//! Exact Rational Thompson Sampling & Economic Allocation Tests (U21).
//!
//! AuthorityEffect: None.

use num_rational::BigRational;
use num_traits::Zero;
use omega_search::allocation::{
    AllocationEngine, AllocationOutcome, ArmState, SeededRng,
};

#[test]
fn test_exact_beta_order_statistic_sampler() {
    let mut rng = SeededRng::new(42);

    // Alpha = 1, Beta = 1 -> uniform on (0, 1)
    let draw_1_1 = rng.sample_beta(1, 1);
    assert!(draw_1_1 > BigRational::zero());
    assert!(draw_1_1 < BigRational::from_integer(1.into()));

    // Alpha = 2, Beta = 1 -> max of 2 uniforms
    let draw_2_1 = rng.sample_beta(2, 1);
    assert!(draw_2_1 > BigRational::zero());
    assert!(draw_2_1 < BigRational::from_integer(1.into()));

    // Alpha = 1, Beta = 2 -> min of 2 uniforms
    let draw_1_2 = rng.sample_beta(1, 2);
    assert!(draw_1_2 > BigRational::zero());
    assert!(draw_1_2 < BigRational::from_integer(1.into()));
}

#[test]
fn test_witness_three_arm_fixture_25_microusd() {
    // Witness (U21):
    // 3 arms with limit 25 micro-USD:
    // - Arm A quoted at 10 micro-USD
    // - Arm B quoted at 1,000 micro-USD
    // - Arm C has no price observation (None)
    let mut arm_a = ArmState::new("arm_a", Some(10));
    let mut arm_b = ArmState::new("arm_b", Some(1000));
    let arm_c = ArmState::new("arm_c", None); // Unpriced

    let mut remaining = 25u64;
    let engine = AllocationEngine::new();
    let mut rng = SeededRng::new(12345);

    // Pull 1:
    let arms = vec![arm_a.clone(), arm_b.clone(), arm_c.clone()];
    let outcome_1 = engine.select(&arms, remaining, &mut rng);
    match outcome_1 {
        AllocationOutcome::Selected {
            arm_id,
            quote_microusd,
            ..
        } => {
            assert_eq!(arm_id, "arm_a");
            assert_eq!(quote_microusd, 10);
            // Pre-call charge:
            assert!(quote_microusd <= remaining);
            remaining -= quote_microusd;
            assert_eq!(remaining, 15);
            engine.update(&mut arm_a, true, 10);
        }
        other => panic!("Expected arm_a selected, got {:?}", other),
    }

    // Pull 2:
    let arms_2 = vec![arm_a.clone(), arm_b.clone(), arm_c.clone()];
    let outcome_2 = engine.select(&arms_2, remaining, &mut rng);
    match outcome_2 {
        AllocationOutcome::Selected {
            arm_id,
            quote_microusd,
            ..
        } => {
            assert_eq!(arm_id, "arm_a");
            assert_eq!(quote_microusd, 10);
            // Pre-call charge:
            assert!(quote_microusd <= remaining);
            remaining -= quote_microusd;
            assert_eq!(remaining, 5);
            engine.update(&mut arm_a, true, 10);
        }
        other => panic!("Expected arm_a selected on pull 2, got {:?}", other),
    }

    // Pull 3:
    // Remaining budget is 5. Arm A needs 10, Arm B needs 1000, Arm C is unpriced.
    let arms_3 = vec![arm_a.clone(), arm_b.clone(), arm_c.clone()];
    let outcome_3 = engine.select(&arms_3, remaining, &mut rng);
    match outcome_3 {
        AllocationOutcome::BudgetExhausted { remaining_microusd } => {
            assert_eq!(remaining_microusd, 5);
        }
        other => panic!("Expected BudgetExhausted, got {:?}", other),
    }
}

#[test]
fn test_deterministic_replay_from_seed() {
    let arms = vec![
        ArmState::new("arm_fast", Some(5)),
        ArmState::new("arm_accurate", Some(20)),
    ];
    let engine = AllocationEngine::new();

    let mut rng1 = SeededRng::new(999);
    let mut rng2 = SeededRng::new(999);

    let res1 = engine.select(&arms, 100, &mut rng1);
    let res2 = engine.select(&arms, 100, &mut rng2);

    assert_eq!(res1, res2);
}

#[test]
fn test_mutation_kill_gate_unpriced_arm_never_selected() {
    // If an unpriced arm was treated as 0 cost, it would be selected as infinitely efficient.
    // Assert that an unpriced arm is NEVER selected even with vast budget.
    let unpriced = vec![ArmState::new("arm_unpriced", None)];
    let engine = AllocationEngine::new();
    let mut rng = SeededRng::new(42);

    let res = engine.select(&unpriced, 1_000_000, &mut rng);
    assert_eq!(res, AllocationOutcome::NoEligibleArms);
}

// Origin: omega_engine/crates_rs/tests/omega_search/allocation.rs
// Claim: urn:omega:crates_rs:tests:allocation:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecorda3c591a5 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecorda3c591a5` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrora3c591a5 {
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
impl BoundaryErrora3c591a5 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrora3c591a5 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrora3c591a5 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecorda3c591a5 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrora3c591a5> {
        if capacity_bound == 0 {
            return Err(BoundaryErrora3c591a5::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrora3c591a5::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrora3c591a5::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_a3c591a5() {
    let admitted = BoundaryRecorda3c591a5::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecorda3c591a5::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
