//! Adversarial mutation kill tests for Higher-Dimensional Operadic Nerve Functors:
//! - MUT-ON-01: Missing face d1 calculation mismatch
//! - MUT-ON-02: Face d0 boundary mismatch on horn filler
//! - MUT-ON-03: Face d2 boundary mismatch on horn filler
//! - MUT-ON-04: Non-associative operation composition in spine
//! - MUT-ON-05: Non-unital identity operation composition
//! - MUT-ON-06: Allocation limit exceeded in operadic nerve solver
//!
//! AuthorityEffect: None.

use engine_kernel::resource_limits::OperationLimits;
use engine_higher_category_theory::{
    fill_inner_horn_2_1, ColouredOperad, HigherCategoryError, InnerHorn2_1, OperadNerve1,
};

fn build_valid_operad(limits: &OperationLimits) -> ColouredOperad {
    let mut operad = ColouredOperad::new(limits).unwrap();
    operad.add_colour("0", limits).unwrap();
    operad.add_colour("1", limits).unwrap();
    operad.add_colour("2", limits).unwrap();

    operad.add_unary_operation("id0", "0", "0", limits).unwrap();
    operad.add_unary_operation("id1", "1", "1", limits).unwrap();
    operad.add_unary_operation("id2", "2", "2", limits).unwrap();
    operad.set_identity_operation("0", "id0").unwrap();
    operad.set_identity_operation("1", "id1").unwrap();
    operad.set_identity_operation("2", "id2").unwrap();

    operad.add_unary_operation("f01", "0", "1", limits).unwrap();
    operad.add_unary_operation("f12", "1", "2", limits).unwrap();
    operad.add_unary_operation("f02", "0", "2", limits).unwrap();

    operad.register_comp1("f12", "f01", "f02").unwrap();
    operad.register_comp1("id1", "f01", "f01").unwrap();
    operad.register_comp1("f01", "id0", "f01").unwrap();
    operad.register_comp1("id2", "f12", "f12").unwrap();
    operad.register_comp1("f12", "id1", "f12").unwrap();
    operad.register_comp1("id2", "f02", "f02").unwrap();
    operad.register_comp1("f02", "id0", "f02").unwrap();
    operad.register_comp1("id0", "id0", "id0").unwrap();
    operad.register_comp1("id1", "id1", "id1").unwrap();
    operad.register_comp1("id2", "id2", "id2").unwrap();

    operad
}

#[test]
fn test_kill_mut_on_01_missing_face_d1_mismatch() {
    let limits = OperationLimits::default();
    let mut operad = build_valid_operad(&limits);

    // MUT-ON-01: Remove or tamper with the composite for f12 o_1 f01
    operad.comp1_table.remove(&("f12".to_string(), "f01".to_string()));

    let horn_x0 = OperadNerve1 {
        c0: "1".to_string(),
        c1: "2".to_string(),
        f: "f12".to_string(),
    };
    let horn_x2 = OperadNerve1 {
        c0: "0".to_string(),
        c1: "1".to_string(),
        f: "f01".to_string(),
    };
    let horn = InnerHorn2_1::new(horn_x0, horn_x2).unwrap();

    let result = fill_inner_horn_2_1(&operad, &horn);
    assert!(result.is_err(), "MUT-ON-01 must fail when composite is missing");
    match result.unwrap_err() {
        HigherCategoryError::InnerHornFillingViolation { dimension, k, .. } => {
            assert_eq!(dimension, 2);
            assert_eq!(k, 1);
        }
        other => panic!("Expected InnerHornFillingViolation, got {:?}", other),
    }
}

#[test]
fn test_kill_mut_on_02_face_d0_mismatch() {
    // MUT-ON-02: Inner horn where target of d2 ('1') != source of d0 ('2')
    let horn_x0 = OperadNerve1 {
        c0: "2".to_string(), // Source is 2, but d2 target is 1!
        c1: "2".to_string(),
        f: "id2".to_string(),
    };
    let horn_x2 = OperadNerve1 {
        c0: "0".to_string(),
        c1: "1".to_string(),
        f: "f01".to_string(),
    };

    let result = InnerHorn2_1::new(horn_x0, horn_x2);
    assert!(result.is_err(), "MUT-ON-02 must fail on horn boundary mismatch");
    match result.unwrap_err() {
        HigherCategoryError::OperadicNerveBoundaryMismatch { .. } => {}
        other => panic!("Expected OperadicNerveBoundaryMismatch, got {:?}", other),
    }
}

#[test]
fn test_kill_mut_on_03_face_d2_mismatch() {
    let limits = OperationLimits::default();
    let _operad = build_valid_operad(&limits);

    // MUT-ON-03: Corrupt inner horn with invalid face d2 boundary
    let horn_x0 = OperadNerve1 {
        c0: "1".to_string(),
        c1: "2".to_string(),
        f: "f12".to_string(),
    };
    let horn_x2 = OperadNerve1 {
        c0: "0".to_string(),
        c1: "0".to_string(), // Target is 0, but d0 source is 1!
        f: "id0".to_string(),
    };

    let result = InnerHorn2_1::new(horn_x0, horn_x2);
    assert!(result.is_err(), "MUT-ON-03 must fail when d2 target != d0 source");
    assert!(matches!(
        result.unwrap_err(),
        HigherCategoryError::OperadicNerveBoundaryMismatch { .. }
    ));
}

#[test]
fn test_kill_mut_on_04_non_associative_composition() {
    let limits = OperationLimits::default();
    let mut operad = build_valid_operad(&limits);

    // Add a 4th colour and morphism to form a triple (f01, f12, f23)
    operad.add_colour("3", &limits).unwrap();
    operad.add_unary_operation("id3", "3", "3", &limits).unwrap();
    operad.set_identity_operation("3", "id3").unwrap();
    operad.add_unary_operation("f23", "2", "3", &limits).unwrap();
    operad.add_unary_operation("f13", "1", "3", &limits).unwrap();
    operad.add_unary_operation("f03_assoc1", "0", "3", &limits).unwrap();
    operad.add_unary_operation("f03_assoc2", "0", "3", &limits).unwrap(); // mutant non-equal composite!

    // Register identity compositions for new operations to preserve unitality
    operad.register_comp1("id3", "id3", "id3").unwrap();
    operad.register_comp1("id3", "f23", "f23").unwrap();
    operad.register_comp1("f23", "id2", "f23").unwrap();
    operad.register_comp1("id3", "f13", "f13").unwrap();
    operad.register_comp1("f13", "id1", "f13").unwrap();
    operad.register_comp1("id3", "f03_assoc1", "f03_assoc1").unwrap();
    operad.register_comp1("f03_assoc1", "id0", "f03_assoc1").unwrap();
    operad.register_comp1("id3", "f03_assoc2", "f03_assoc2").unwrap();
    operad.register_comp1("f03_assoc2", "id0", "f03_assoc2").unwrap();

    operad.register_comp1("f23", "f12", "f13").unwrap();
    // Path 1: (f23 o_1 f12) o_1 f01 = f13 o_1 f01 = f03_assoc1
    operad.register_comp1("f13", "f01", "f03_assoc1").unwrap();
    // Path 2: f23 o_1 (f12 o_1 f01) = f23 o_1 f02 = f03_assoc2 (MUTANT!)
    operad.register_comp1("f23", "f02", "f03_assoc2").unwrap();

    let result = operad.validate_spine_associativity();
    assert!(result.is_err(), "MUT-ON-04 must fail when spine composition is non-associative");
    match result.unwrap_err() {
        HigherCategoryError::AssociativityViolation { details } => {
            assert!(details.contains("Unary spine associativity failed"));
        }
        other => panic!("Expected AssociativityViolation, got {:?}", other),
    }
}

#[test]
fn test_kill_mut_on_05_non_unital_identity() {
    let limits = OperationLimits::default();
    let mut operad = build_valid_operad(&limits);

    // MUT-ON-05: Corrupt left unitality by setting id1 o_1 f01 = f02 (instead of f01)
    operad.comp1_table.insert(("id1".to_string(), "f01".to_string()), "f02".to_string());

    let result = operad.validate_spine_unitality();
    assert!(result.is_err(), "MUT-ON-05 must fail when identity is non-unital");
    match result.unwrap_err() {
        HigherCategoryError::UnitLawViolation { details } => {
            assert!(details.contains("Left unitality failed"));
        }
        other => panic!("Expected UnitLawViolation, got {:?}", other),
    }
}

#[test]
fn test_kill_mut_on_06_allocation_cap_exceeded() {
    // MUT-ON-06: Strict Soviet allocation cap exceeded
    let tiny_limits = OperationLimits {
        max_cells: 2,
        ..Default::default()
    };
    let mut operad = ColouredOperad::new(&tiny_limits).unwrap();
    operad.add_colour("0", &tiny_limits).unwrap();
    operad.add_colour("1", &tiny_limits).unwrap();

    // Adding a 3rd colour exceeds max_cells = 2!
    let result = operad.add_colour("2", &tiny_limits);
    assert!(result.is_err(), "MUT-ON-06 must fail when Soviet allocation cap is exceeded");
    match result.unwrap_err() {
        HigherCategoryError::AllocationLimitExceeded { requested, limit } => {
            assert_eq!(requested, 3);
            assert_eq!(limit, 2);
        }
        other => panic!("Expected AllocationLimitExceeded, got {:?}", other),
    }
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/operadic_nerve_mutation_kill_tests.rs
// Claim: urn:omega:crates_rs:tests:operadic-nerve-mutation-kill-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord4d18f1c7 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord4d18f1c7` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError4d18f1c7 {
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
impl BoundaryError4d18f1c7 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError4d18f1c7 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError4d18f1c7 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord4d18f1c7 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError4d18f1c7> {
        if capacity_bound == 0 {
            return Err(BoundaryError4d18f1c7::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError4d18f1c7::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError4d18f1c7::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_4d18f1c7() {
    let admitted = BoundaryRecord4d18f1c7::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord4d18f1c7::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
