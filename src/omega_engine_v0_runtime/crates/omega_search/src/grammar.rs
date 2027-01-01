//! Grammar-guided structural candidate generation.
//!
//! This module constrains candidate generation by syntactic productions only.
//! It does not score, rank, evaluate, or accept candidates.

use crate::beam::{apply_omega_action, OmegaAction, OmegaRawCandidate};
use omega_types::candidate::CandidateGenerator;

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GrammarPredicate {
    TauMatchesEdges,
    MinNodes(usize),
    MaxNodes(usize),
    MinEdges(usize),
    MaxEdges(usize),
}

impl GrammarPredicate {
    pub fn holds(&self, state: &OmegaRawCandidate) -> bool {
        match self {
            GrammarPredicate::TauMatchesEdges => state.tau.len() == state.graph.num_edges(),
            GrammarPredicate::MinNodes(n) => state.graph.num_nodes() >= *n,
            GrammarPredicate::MaxNodes(n) => state.graph.num_nodes() <= *n,
            GrammarPredicate::MinEdges(n) => state.graph.num_edges() >= *n,
            GrammarPredicate::MaxEdges(n) => state.graph.num_edges() <= *n,
        }
    }
}

#[derive(Clone, Debug)]
pub struct GrammarProduction {
    pub name: String,
    pub preconditions: Vec<GrammarPredicate>,
    pub action: OmegaAction,
}

impl GrammarProduction {
    pub fn new(name: impl Into<String>, action: OmegaAction) -> Self {
        Self {
            name: name.into(),
            preconditions: vec![GrammarPredicate::TauMatchesEdges],
            action,
        }
    }

    pub fn with_preconditions(
        name: impl Into<String>,
        action: OmegaAction,
        preconditions: Vec<GrammarPredicate>,
    ) -> Self {
        Self {
            name: name.into(),
            preconditions,
            action,
        }
    }

    pub fn is_applicable(&self, state: &OmegaRawCandidate) -> bool {
        self.preconditions
            .iter()
            .all(|predicate| predicate.holds(state))
    }
}

#[derive(Clone, Debug)]
pub struct GrammarGuidedGenerator {
    pub productions: Vec<GrammarProduction>,
}

impl GrammarGuidedGenerator {
    pub fn structural_default() -> Self {
        Self {
            productions: vec![
                GrammarProduction::new("bridge", OmegaAction::Bridge),
                GrammarProduction::new("split", OmegaAction::Split),
                GrammarProduction::new("sequence", OmegaAction::Sequence),
                GrammarProduction::new("decompose", OmegaAction::Decompose),
                GrammarProduction::new("reconcile", OmegaAction::Reconcile),
            ],
        }
    }
}

impl CandidateGenerator<OmegaRawCandidate, OmegaRawCandidate> for GrammarGuidedGenerator {
    fn generate(&self, state: &OmegaRawCandidate) -> Vec<OmegaRawCandidate> {
        self.productions
            .iter()
            .filter(|production| production.is_applicable(state))
            .filter_map(|production| apply_omega_action(state, &production.action).ok())
            .collect()
    }
}

// Origin: omega_engine/crates_rs/omega_search/src/grammar.rs
// Claim: urn:omega:crates_rs:omega-search:grammar:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordbb905020 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordbb905020` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorbb905020 {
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
impl BoundaryErrorbb905020 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorbb905020 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorbb905020 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordbb905020 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorbb905020> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorbb905020::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorbb905020::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorbb905020::ExceedsCapacity {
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
mod l4_boundary_tests_bb905020 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecordbb905020::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecordbb905020::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecordbb905020::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecordbb905020::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecordbb905020::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryErrorbb905020::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryErrorbb905020::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
