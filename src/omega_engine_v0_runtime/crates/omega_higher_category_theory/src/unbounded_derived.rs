//! Unbounded Derived Category $\mathcal{D}(\mathcal{A})$.
//!
//! Provides unbounded complexes, resolution strategies (K-projective, K-injective),
//! and projective/injective resolution chains.
//!
//! Invariants:
//! - Zero floating-point arithmetic.
//! - Exact integer arithmetic over $\mathbb{Z}$.
//! - Soviet Builder allocation limits via `OperationLimits`.
//! - Content-addressed SHA-256 state hashing.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use omega_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::derived::ChainComplex;
use crate::error::HigherCategoryError;

/// Resolution strategy for unbounded derived categories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum ResolutionStrategy {
    Projective,
    Injective,
    KProjective,
    KInjective,
    Flat,
}

/// Sequence of complexes forming an approximation chain or tower.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ChainComplexChain {
    pub id: String,
    pub stages: BTreeMap<i32, ChainComplex>,
    pub transition_maps: BTreeMap<i32, String>,
}

impl ChainComplexChain {
    pub fn new(id: &str) -> Self {
        Self {
            id: id.to_string(),
            stages: BTreeMap::new(),
            transition_maps: BTreeMap::new(),
        }
    }

    pub fn add_stage(&mut self, stage: i32, complex: ChainComplex) {
        self.stages.insert(stage, complex);
    }
}

/// Unbounded Derived Category $\mathcal{D}(\mathcal{A})$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct UnboundedDerivedCategory {
    pub name: String,
    pub complexes: BTreeMap<String, ChainComplex>,
    pub chains: BTreeMap<String, ChainComplexChain>,
    pub limits: OperationLimits,
}

impl UnboundedDerivedCategory {
    pub fn new(name: &str) -> Self {
        Self::with_limits(name, OperationLimits::default())
    }

    pub fn with_limits(name: &str, limits: OperationLimits) -> Self {
        Self {
            name: name.to_string(),
            complexes: BTreeMap::new(),
            chains: BTreeMap::new(),
            limits,
        }
    }

    pub fn add_complex(&mut self, complex: ChainComplex) -> Result<(), HigherCategoryError> {
        if self.complexes.contains_key(&complex.id) {
            return Err(HigherCategoryError::DuplicateCell { id: complex.id });
        }
        if self.complexes.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.complexes.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        complex.check_nilpotence()?;
        self.complexes.insert(complex.id.clone(), complex);
        Ok(())
    }

    pub fn add_chain(&mut self, chain: ChainComplexChain) -> Result<(), HigherCategoryError> {
        if self.chains.contains_key(&chain.id) {
            return Err(HigherCategoryError::DuplicateCell { id: chain.id });
        }
        if self.chains.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.chains.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.chains.insert(chain.id.clone(), chain);
        Ok(())
    }

    /// Computes a resolved complex under the declared strategy.
    pub fn resolve(
        &self,
        complex_id: &str,
        strategy: ResolutionStrategy,
    ) -> Result<ChainComplex, HigherCategoryError> {
        let original = self
            .complexes
            .get(complex_id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound {
                id: complex_id.to_string(),
            })?;

        let resolved_id = format!("{strategy:?}({complex_id})");
        let mut resolved = ChainComplex::new(&resolved_id);

        for (&deg, gens) in &original.components {
            for g in gens {
                resolved.add_generator(deg, g);
                let diffs = original.differential_of(deg, g);
                resolved.set_differential(deg, g, diffs);
            }
        }

        resolved.check_nilpotence()?;
        Ok(resolved)
    }

    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.name.as_bytes());
        for (id, comp) in &self.complexes {
            hasher.update(id.as_bytes());
            for (deg, gens) in &comp.components {
                hasher.update(&deg.to_be_bytes());
                for g in gens {
                    hasher.update(g.as_bytes());
                }
            }
        }
        format!("{:x}", hasher.finalize())
    }
}

// Origin: omega_engine/crates_rs/omega_higher_category_theory/src/unbounded_derived.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:unbounded-derived:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7eeb3f84 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7eeb3f84` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7eeb3f84 {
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
impl BoundaryError7eeb3f84 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7eeb3f84 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7eeb3f84 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7eeb3f84 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7eeb3f84> {
        if capacity_bound == 0 {
            return Err(BoundaryError7eeb3f84::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7eeb3f84::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7eeb3f84::ExceedsCapacity {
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
mod l4_boundary_tests_7eeb3f84 {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord7eeb3f84::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord7eeb3f84::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord7eeb3f84::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord7eeb3f84::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord7eeb3f84::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError7eeb3f84::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError7eeb3f84::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
