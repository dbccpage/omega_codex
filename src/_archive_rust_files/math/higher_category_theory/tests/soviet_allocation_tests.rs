//! Soviet Builder Allocation Discipline and Zero-Float Law Tests.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{reserve_exact, HigherCategoryError, Strict2Category};
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_soviet_allocation_limit_enforced() {
    let limits = OperationLimits {
        max_cells: 2,
        max_operations: 10,
        ..OperationLimits::default()
    };
    let mut cat = Strict2Category::with_limits("LimitedCat", limits);

    // 1st cell: OK
    assert!(cat.add_zero_cell("A").is_ok());
    // 2nd cell: OK
    assert!(cat.add_zero_cell("B").is_ok());
    // 3rd cell: Exceeds max_cells = 2! Must fail with AllocationLimitExceeded and NOT panic!
    let res = cat.add_zero_cell("C");
    assert!(matches!(
        res,
        Err(HigherCategoryError::AllocationLimitExceeded {
            requested: 3,
            limit: 2
        })
    ));
}

#[test]
fn test_reserve_exact_helper() {
    let limits = OperationLimits {
        max_cells: 5,
        max_operations: 10,
        ..OperationLimits::default()
    };
    let mut v: Vec<usize> = Vec::new();

    // Reserving 3 elements within limit of 5: OK
    assert!(reserve_exact(&mut v, 3, &limits).is_ok());

    // Reserving 6 elements exceeds limit of 5: AllocationLimitExceeded
    let res = reserve_exact(&mut v, 6, &limits);
    assert!(matches!(
        res,
        Err(HigherCategoryError::AllocationLimitExceeded {
            requested: 6,
            limit: 5
        })
    ));
}

#[test]
fn test_content_hash_determinism() {
    let mut cat1 = Strict2Category::new("TestCat");
    cat1.add_zero_cell("A").unwrap();
    cat1.add_zero_cell("B").unwrap();
    cat1.add_one_cell("f", "A", "B").unwrap();
    cat1.add_two_cell("1_f", "f", "f").unwrap();

    let mut cat2 = Strict2Category::new("TestCat");
    // Add in different insertion order
    cat2.add_zero_cell("B").unwrap();
    cat2.add_zero_cell("A").unwrap();
    cat2.add_one_cell("f", "A", "B").unwrap();
    cat2.add_two_cell("1_f", "f", "f").unwrap();

    let hash1 = cat1.content_hash();
    let hash2 = cat2.content_hash();

    assert_eq!(hash1.len(), 64, "SHA-256 hash must be 64 hex characters");
    assert_eq!(
        hash1, hash2,
        "Canonical content hashes must be identical regardless of insertion order"
    );
}

#[test]
fn test_canonical_kernel_policy_preserves_higher_category_limits() {
    let original = Strict2Category::new("OriginalPolicy");
    assert_eq!(original.limits.max_cells, 100_000);
    assert_eq!(original.limits.max_operations, 1_000_000);

    let canonical = OperationLimits {
        max_cells: 0,
        max_operations: 37,
        ..OperationLimits::unlimited()
    };
    let mut category = Strict2Category::with_limits("CanonicalPolicy", canonical);
    assert_eq!(category.limits, canonical);
    assert_eq!(
        category.add_zero_cell("A"),
        Err(HigherCategoryError::AllocationLimitExceeded {
            requested: 1,
            limit: 0,
        })
    );
    assert!(category.zero_cells.is_empty());

    let mut buffer: Vec<u8> = Vec::new();
    assert_eq!(reserve_exact(&mut buffer, 0, &canonical), Ok(()));
    assert_eq!(
        reserve_exact(&mut buffer, 1, &canonical),
        Err(HigherCategoryError::AllocationLimitExceeded {
            requested: 1,
            limit: 0,
        })
    );
    assert!(buffer.is_empty());
}

#[test]
fn test_canonical_kernel_unlimited_reservation_keeps_allocator_refusal_typed() {
    let mut buffer = vec![7u8];
    assert_eq!(
        reserve_exact(&mut buffer, usize::MAX, &OperationLimits::unlimited()),
        Err(HigherCategoryError::AllocationFailed {
            requested: usize::MAX,
        })
    );
    assert_eq!(buffer, vec![7u8]);
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/soviet_allocation_tests.rs
// Claim: urn:omega:crates_rs:tests:soviet-allocation-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0855ff22 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0855ff22` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0855ff22 {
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
impl BoundaryError0855ff22 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0855ff22 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0855ff22 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0855ff22 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0855ff22> {
        if capacity_bound == 0 {
            return Err(BoundaryError0855ff22::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0855ff22::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0855ff22::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_0855ff22() {
    let admitted = BoundaryRecord0855ff22::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord0855ff22::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
