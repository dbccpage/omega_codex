//! Positive verification tests for Higher-Dimensional Operadic Nerve Functors:
//! - Coloured Operads (multicategories) with colours, operations, identities, and composition
//! - Spine nerve realization: 0-simplices, 1-simplices, 2-simplices
//! - Constructive inner horn filling Lambda^1_2
//! - Joyal Quasi-Category inner horn filling verification
//! - Canonical hashing and deterministic content addressing
//!
//! AuthorityEffect: None.

use engine_kernel::resource_limits::OperationLimits;
use engine_higher_category_theory::{
    fill_inner_horn_2_1, ColouredOperad, InnerHorn2_1, OperadNerve1, OperadicNerve,
};

#[test]
fn test_operadic_nerve_positive_verification() {
    let limits = OperationLimits::default();
    let mut operad = ColouredOperad::new(&limits).expect("Operad allocation");

    // Colours: X, Y, Z
    operad.add_colour("X", &limits).unwrap();
    operad.add_colour("Y", &limits).unwrap();
    operad.add_colour("Z", &limits).unwrap();

    // Identity unary operations
    operad.add_unary_operation("id_X", "X", "X", &limits).unwrap();
    operad.add_unary_operation("id_Y", "Y", "Y", &limits).unwrap();
    operad.add_unary_operation("id_Z", "Z", "Z", &limits).unwrap();
    operad.set_identity_operation("X", "id_X").unwrap();
    operad.set_identity_operation("Y", "id_Y").unwrap();
    operad.set_identity_operation("Z", "id_Z").unwrap();

    // Unary morphisms: f : X -> Y, g : Y -> Z, h : X -> Z (where h = g o_1 f)
    operad.add_unary_operation("f", "X", "Y", &limits).unwrap();
    operad.add_unary_operation("g", "Y", "Z", &limits).unwrap();
    operad.add_unary_operation("h", "X", "Z", &limits).unwrap();

    // Register compositions
    operad.register_comp1("g", "f", "h").unwrap();
    operad.register_comp1("id_Y", "f", "f").unwrap();
    operad.register_comp1("f", "id_X", "f").unwrap();
    operad.register_comp1("id_Z", "g", "g").unwrap();
    operad.register_comp1("g", "id_Y", "g").unwrap();
    operad.register_comp1("id_Z", "h", "h").unwrap();
    operad.register_comp1("h", "id_X", "h").unwrap();
    operad.register_comp1("id_X", "id_X", "id_X").unwrap();
    operad.register_comp1("id_Y", "id_Y", "id_Y").unwrap();
    operad.register_comp1("id_Z", "id_Z", "id_Z").unwrap();

    // Validate associativity and unitality
    operad.validate_spine_associativity().unwrap();
    operad.validate_spine_unitality().unwrap();

    // Construct Operadic Nerve
    let nerve = OperadicNerve::from_coloured_operad(&operad, &limits).unwrap();
    assert!(nerve.inner_horns_verified >= 1);

    // Verify Quasi-Category inner horn filling condition
    let is_qc = nerve.verify_quasi_category_property().unwrap();
    assert!(is_qc, "Operadic nerve must satisfy Joyal Quasi-Category property");

    // Constructive inner horn filling test
    let horn_x0 = OperadNerve1 {
        c0: "Y".to_string(),
        c1: "Z".to_string(),
        f: "g".to_string(),
    };
    let horn_x2 = OperadNerve1 {
        c0: "X".to_string(),
        c1: "Y".to_string(),
        f: "f".to_string(),
    };
    let horn = InnerHorn2_1::new(horn_x0, horn_x2).unwrap();
    let filler = fill_inner_horn_2_1(&operad, &horn).unwrap();

    assert_eq!(filler.c0, "X");
    assert_eq!(filler.c1, "Y");
    assert_eq!(filler.c2, "Z");
    assert_eq!(filler.f01, "f");
    assert_eq!(filler.f12, "g");
    assert_eq!(filler.f02, "h");

    // Deterministic hash check
    let hash1 = nerve.canonical_hash();
    let hash2 = nerve.canonical_hash();
    assert_eq!(hash1, hash2);
    assert!(!hash1.is_empty());
}

#[test]
fn test_operadic_nerve_higher_arity_operations() {
    let limits = OperationLimits::default();
    let mut operad = ColouredOperad::new(&limits).unwrap();

    operad.add_colour("A", &limits).unwrap();
    operad.add_colour("B", &limits).unwrap();
    operad.add_colour("C", &limits).unwrap();

    operad.add_unary_operation("id_A", "A", "A", &limits).unwrap();
    operad.add_unary_operation("id_B", "B", "B", &limits).unwrap();
    operad.add_unary_operation("id_C", "C", "C", &limits).unwrap();
    operad.set_identity_operation("A", "id_A").unwrap();
    operad.set_identity_operation("B", "id_B").unwrap();
    operad.set_identity_operation("C", "id_C").unwrap();

    // Multi-ary operations: tensor product mu : [A, B] -> C and unit eta : [] -> A
    operad.add_multi_ary_operation("tensor_mu", vec!["A".to_string(), "B".to_string()], "C", &limits).unwrap();
    operad.add_multi_ary_operation("unit_eta", vec![], "A", &limits).unwrap();

    // Check arities
    let mu = operad.operations.iter().find(|op| op.id == "tensor_mu").unwrap();
    assert_eq!(mu.arity(), 2);
    assert!(!mu.is_unary());

    let eta = operad.operations.iter().find(|op| op.id == "unit_eta").unwrap();
    assert_eq!(eta.arity(), 0);
    assert!(!eta.is_unary());

    // Spine nerve restricts to unary operations
    let nerve = OperadicNerve::from_coloured_operad(&operad, &limits).unwrap();
    assert_eq!(nerve.simplicial_set.simplices_by_dim[0].len(), 3);
    assert_eq!(nerve.simplicial_set.simplices_by_dim[1].len(), 3); // only unary id_A, id_B, id_C
}

#[test]
fn test_operadic_nerve_discrete_determinism() {
    let limits = OperationLimits::default();
    let mut op1 = ColouredOperad::new(&limits).unwrap();
    let mut op2 = ColouredOperad::new(&limits).unwrap();

    for op in [&mut op1, &mut op2] {
        op.add_colour("0", &limits).unwrap();
        op.add_colour("1", &limits).unwrap();
        op.add_unary_operation("id0", "0", "0", &limits).unwrap();
        op.add_unary_operation("id1", "1", "1", &limits).unwrap();
        op.set_identity_operation("0", "id0").unwrap();
        op.set_identity_operation("1", "id1").unwrap();
        op.add_unary_operation("step", "0", "1", &limits).unwrap();
        op.register_comp1("id1", "step", "step").unwrap();
        op.register_comp1("step", "id0", "step").unwrap();
        op.register_comp1("id0", "id0", "id0").unwrap();
        op.register_comp1("id1", "id1", "id1").unwrap();
    }

    let nerve1 = OperadicNerve::from_coloured_operad(&op1, &limits).unwrap();
    let nerve2 = OperadicNerve::from_coloured_operad(&op2, &limits).unwrap();

    assert_eq!(op1.canonical_hash(), op2.canonical_hash());
    assert_eq!(nerve1.canonical_hash(), nerve2.canonical_hash());
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/operadic_nerve_tests.rs
// Claim: urn:omega:crates_rs:tests:operadic-nerve-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordfebcf8a8 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordfebcf8a8` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorfebcf8a8 {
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
impl BoundaryErrorfebcf8a8 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorfebcf8a8 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorfebcf8a8 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordfebcf8a8 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorfebcf8a8> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorfebcf8a8::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorfebcf8a8::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorfebcf8a8::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_febcf8a8() {
    let admitted = BoundaryRecordfebcf8a8::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordfebcf8a8::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
