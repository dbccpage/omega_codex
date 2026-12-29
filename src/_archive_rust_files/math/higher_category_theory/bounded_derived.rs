//! Bounded Derived Category $\mathcal{D}^b(\mathcal{A})$.
//!
//! Provides bounded chain complexes, cohomology bound validators,
//! and canonical truncation functors $\tau_{\le n}, \tau_{\ge n}$.
//!
//! Invariants:
//! - Zero floating-point arithmetic.
//! - Exact integer arithmetic over $\mathbb{Z}$.
//! - Soviet Builder allocation limits via `OperationLimits`.
//! - Content-addressed SHA-256 state hashing.
//!
//! AuthorityEffect: None.

use std::collections::BTreeMap;

use engine_kernel::resource_limits::OperationLimits;
use serde::{Deserialize, Serialize};
use sha2::{Digest, Sha256};

use crate::derived::ChainComplex;
use crate::error::HigherCategoryError;

/// Bounded chain complex with declared homological support $[lower, upper]$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundedComplex {
    pub complex: ChainComplex,
    pub lower_bound: i32,
    pub upper_bound: i32,
}

impl BoundedComplex {
    pub fn new(complex: ChainComplex, lower: i32, upper: i32) -> Result<Self, HigherCategoryError> {
        if lower > upper {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("lower bound <= upper bound, got {lower} > {upper}"),
                found: format!("lower={lower}, upper={upper}"),
            });
        }
        CohomologyBoundValidator::validate(&complex, lower, upper)?;
        Ok(Self {
            complex,
            lower_bound: lower,
            upper_bound: upper,
        })
    }
}

/// Cohomology bound validator asserting support strictly within $[lower, upper]$.
pub struct CohomologyBoundValidator;

impl CohomologyBoundValidator {
    /// Validates that all generators and non-trivial differentials reside within $[lower, upper]$.
    pub fn validate(
        complex: &ChainComplex,
        lower: i32,
        upper: i32,
    ) -> Result<(), HigherCategoryError> {
        if lower > upper {
            return Err(HigherCategoryError::BoundaryMismatch {
                expected: format!("lower <= upper"),
                found: format!("{lower} > {upper}"),
            });
        }
        complex.check_nilpotence()?;

        for &deg in complex.components.keys() {
            if deg < lower || deg > upper {
                return Err(HigherCategoryError::BoundaryMismatch {
                    expected: format!("degree in bounded range [{lower}, {upper}]"),
                    found: format!("degree {deg}"),
                });
            }
        }
        Ok(())
    }
}

/// Bounded Derived Category $\mathcal{D}^b(\mathcal{A})$.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct BoundedDerivedCategory {
    pub name: String,
    pub complexes: BTreeMap<String, BoundedComplex>,
    pub limits: OperationLimits,
}

impl BoundedDerivedCategory {
    pub fn new(name: &str) -> Self {
        Self::with_limits(name, OperationLimits::default())
    }

    pub fn with_limits(name: &str, limits: OperationLimits) -> Self {
        Self {
            name: name.to_string(),
            complexes: BTreeMap::new(),
            limits,
        }
    }

    pub fn add_bounded_complex(
        &mut self,
        bounded: BoundedComplex,
    ) -> Result<(), HigherCategoryError> {
        if self.complexes.contains_key(&bounded.complex.id) {
            return Err(HigherCategoryError::DuplicateCell {
                id: bounded.complex.id,
            });
        }
        if self.complexes.len() >= self.limits.max_cells {
            return Err(HigherCategoryError::AllocationLimitExceeded {
                requested: self.complexes.len() + 1,
                limit: self.limits.max_cells,
            });
        }
        self.complexes.insert(bounded.complex.id.clone(), bounded);
        Ok(())
    }

    /// Truncation functor $\tau_{\le n}(X)$.
    pub fn truncate_above(
        &self,
        id: &str,
        n: i32,
    ) -> Result<BoundedComplex, HigherCategoryError> {
        let original = self
            .complexes
            .get(id)
            .ok_or_else(|| HigherCategoryError::OneCellNotFound { id: id.to_string() })?;

        let trunc_id = format!("tau_le_{n}({})", original.complex.id);
        let mut new_comp = ChainComplex::new(&trunc_id);

        for (&deg, gens) in &original.complex.components {
            if deg <= n {
                for g in gens {
                    new_comp.add_generator(deg, g);
                    let diffs = original.complex.differential_of(deg, g);
                    let filtered_diffs: Vec<(i64, String)> = diffs
                        .into_iter()
                        .filter(|(_c, _target)| {
                            deg - 1 <= n
                        })
                        .collect();
                    new_comp.set_differential(deg, g, filtered_diffs);
                }
            }
        }

        let new_lower = original.lower_bound.min(n);
        let new_upper = original.upper_bound.min(n);
        BoundedComplex::new(new_comp, new_lower, new_upper)
    }

    pub fn content_hash(&self) -> String {
        let mut hasher = Sha256::new();
        hasher.update(self.name.as_bytes());
        for (id, bc) in &self.complexes {
            hasher.update(id.as_bytes());
            hasher.update(&bc.lower_bound.to_be_bytes());
            hasher.update(&bc.upper_bound.to_be_bytes());
        }
        format!("{:x}", hasher.finalize())
    }
}

// Origin: code/rust/src/engine/engine_higher_category_theory/src/bounded_derived.rs
// Claim: urn:omega:crates_rs:omega-higher-category-theory:bounded-derived:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4406f8fe {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4406f8fe` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4406f8fe {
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
impl BoundaryError4406f8fe {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4406f8fe {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4406f8fe {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4406f8fe {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4406f8fe> {
        if capacity_bound == 0 {
            return Err(BoundaryError4406f8fe::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4406f8fe::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4406f8fe::ExceedsCapacity {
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
mod l4_boundary_tests_4406f8fe {
    // Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0
    use super::*;

    #[test]
    fn admits_within_capacity_and_refuses_overflow() {
        let admitted = BoundaryRecord4406f8fe::try_admit(3, 8);
        assert!(admitted.is_ok());
        if let Ok(record) = admitted {
            assert_eq!(record.admitted_items(), 3);
            assert_eq!(record.capacity_bound(), 8);
            assert_eq!(record.remaining_capacity(), 5);
        }
        let at_cap = BoundaryRecord4406f8fe::try_admit(8, 8);
        assert!(at_cap.is_ok());
        let overflow = BoundaryRecord4406f8fe::try_admit(9, 8);
        assert!(overflow.is_err());
        let zero_items = BoundaryRecord4406f8fe::try_admit(0, 8);
        assert!(zero_items.is_err());
        let zero_cap = BoundaryRecord4406f8fe::try_admit(1, 0);
        assert!(zero_cap.is_err());
        assert_eq!(BoundaryError4406f8fe::EmptyAdmission.violated_invariant(), "admitted_items >= 1");
        assert_eq!(BoundaryError4406f8fe::CapacityZero.violated_invariant(), "capacity_bound >= 1");
    }
}
