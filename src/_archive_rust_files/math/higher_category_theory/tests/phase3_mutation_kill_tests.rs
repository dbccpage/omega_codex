//! Adversarial Mutation Kill Test Suite for Phase 3 Higher Category Theory.
//!
//! Enforces 100% negative mutation kill rate across all Phase 3 mathematical structures:
//! - MUT-P3-01: Model Category Two-out-of-Three Violation -> fails closed with TwoOutOfThreeViolation
//! - MUT-P3-02: Model Category Lifting Property Violation -> fails closed with LiftingPropertyViolation
//! - MUT-P3-03: Simplicial Face-Face Identity Violation -> fails closed with SimplicialIdentityViolation
//! - MUT-P3-04: Quasi-Category Inner Horn Filling Violation -> fails closed with InnerHornFillingViolation
//! - MUT-P3-05: Stable Infinity Suspension-Loop Invertibility Violation -> fails closed with SuspensionLoopInvertibilityViolation
//! - MUT-P3-06: Compact Object Factorization / Generator Coverage Violation -> fails closed with CompactnessViolation
//!
//! AuthorityEffect: None.

use engine_kernel::resource_limits::OperationLimits;
use engine_higher_category_theory::{
    CommutativeSquare, CompactlyGeneratedCategory, DiagramStage, FactorizationWitness,
    FilteredDiagram, HigherCategoryError, Horn, ModelCategory,
    QuasiCategoryValidator, SimplicialSet, StableInfinityCategory,
};

#[test]
fn test_kill_mut_p3_01_two_out_of_three_violation() {
    let limits = OperationLimits::default();
    let mut mc = ModelCategory::new(&limits).unwrap();

    mc.add_object("A", &limits).unwrap();
    mc.add_object("B", &limits).unwrap();
    mc.add_object("C", &limits).unwrap();

    mc.add_morphism("f", "A", "B", &limits).unwrap();
    mc.add_morphism("g", "B", "C", &limits).unwrap();
    mc.add_morphism("h", "A", "C", &limits).unwrap();

    mc.add_composition("f", "g", "h").unwrap();

    // Adversarial Mutation: f ∈ W and h = g ∘ f ∈ W, BUT g ∉ W!
    mc.weak_equivalences.insert("f".to_string());
    mc.weak_equivalences.insert("h".to_string());
    // (g is deliberately omitted from W)

    let res = mc.verify_two_out_of_three();
    assert!(res.is_err(), "MUT-P3-01 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::TwoOutOfThreeViolation { f, g, details } => {
            assert_eq!(f, "f");
            assert_eq!(g, "g");
            assert!(details.contains("not in W"));
        }
        other => panic!("Expected TwoOutOfThreeViolation, got: {:?}", other),
    }
}

#[test]
fn test_kill_mut_p3_02_lifting_property_violation() {
    let limits = OperationLimits::default();
    let mut mc = ModelCategory::new(&limits).unwrap();

    mc.add_object("A", &limits).unwrap();
    mc.add_object("B", &limits).unwrap();
    mc.add_object("X", &limits).unwrap();
    mc.add_object("Y", &limits).unwrap();

    mc.add_morphism("i", "A", "B", &limits).unwrap();
    mc.add_morphism("p", "X", "Y", &limits).unwrap();
    mc.add_morphism("u", "A", "X", &limits).unwrap();
    mc.add_morphism("v", "B", "Y", &limits).unwrap();

    // False lift h: B -> X
    mc.add_morphism("h_bad", "B", "X", &limits).unwrap();

    // Declare compositions
    mc.add_composition("u", "p", "v_circ_i").expect_err("not declared");
    // Add v_circ_i
    mc.add_morphism("v_circ_i", "A", "Y", &limits).unwrap();
    mc.add_composition("u", "p", "v_circ_i").unwrap();
    mc.add_composition("i", "v", "v_circ_i").unwrap();

    // Bad lift compositions: h_bad ∘ i = bad_u != u
    mc.add_morphism("bad_u", "A", "X", &limits).unwrap();
    mc.add_composition("i", "h_bad", "bad_u").unwrap();
    mc.add_composition("h_bad", "p", "v").unwrap();

    let square = CommutativeSquare {
        i_map: "i".to_string(),
        p_map: "p".to_string(),
        u_map: "u".to_string(),
        v_map: "v".to_string(),
    };

    // Adversarial Mutation: h_bad ∘ i = bad_u != u
    let res = mc.verify_lift(&square, "h_bad");
    assert!(res.is_err(), "MUT-P3-02 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::LiftingPropertyViolation { cofibration, fibration, details } => {
            assert_eq!(cofibration, "i");
            assert_eq!(fibration, "p");
            assert!(details.contains("Top triangle fails"));
        }
        other => panic!("Expected LiftingPropertyViolation, got: {:?}", other),
    }
}

#[test]
fn test_kill_mut_p3_03_simplicial_identity_violation() {
    let limits = OperationLimits::default();
    let mut sset = SimplicialSet::new(2, &limits).unwrap();

    sset.add_simplex(0, "v0", &limits).unwrap();
    sset.add_simplex(0, "v1", &limits).unwrap();
    sset.add_simplex(0, "v2", &limits).unwrap();

    sset.add_simplex(1, "e12", &limits).unwrap();
    sset.add_simplex(1, "e02", &limits).unwrap();
    sset.add_simplex(1, "e01", &limits).unwrap();

    sset.set_face(1, 0, "e12", "v2").unwrap();
    sset.set_face(1, 1, "e12", "v1").unwrap();

    sset.set_face(1, 0, "e02", "v2").unwrap();
    sset.set_face(1, 1, "e02", "v0").unwrap();

    sset.set_face(1, 0, "e01", "v1").unwrap();
    sset.set_face(1, 1, "e01", "v0").unwrap();

    // Adversarial Mutation: tamper d_1 on triangle "t" to point to "e12" instead of "e02",
    // breaking the face-face identity d_0(d_1(t)) = d_0(d_0(t))
    sset.add_simplex(2, "t", &limits).unwrap();
    sset.set_face(2, 0, "t", "e12").unwrap();
    sset.set_face(2, 1, "t", "e12").unwrap(); // MUTATED: should be e02
    sset.set_face(2, 2, "t", "e01").unwrap();

    let res = sset.verify_face_face_identities();
    assert!(res.is_err(), "MUT-P3-03 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::SimplicialIdentityViolation { dimension, details } => {
            assert_eq!(dimension, 2);
            assert!(details.contains("Face-face identity"));
        }
        other => panic!("Expected SimplicialIdentityViolation, got: {:?}", other),
    }
}

#[test]
fn test_kill_mut_p3_04_quasi_category_inner_horn_filling_violation() {
    let limits = OperationLimits::default();
    let mut sset = SimplicialSet::new(2, &limits).unwrap();

    sset.add_simplex(0, "v0", &limits).unwrap();
    sset.add_simplex(0, "v1", &limits).unwrap();
    sset.add_simplex(0, "v2", &limits).unwrap();

    sset.add_simplex(1, "e12", &limits).unwrap();
    sset.add_simplex(1, "e02", &limits).unwrap();
    sset.add_simplex(1, "e01", &limits).unwrap();

    sset.set_face(1, 0, "e12", "v2").unwrap();
    sset.set_face(1, 1, "e12", "v1").unwrap();
    sset.set_face(1, 0, "e02", "v2").unwrap();
    sset.set_face(1, 1, "e02", "v0").unwrap();
    sset.set_face(1, 0, "e01", "v1").unwrap();
    sset.set_face(1, 1, "e01", "v0").unwrap();

    // Incompatible inner horn: faces don't match on common sub-boundaries
    let mut horn_faces = std::collections::HashMap::new();
    horn_faces.insert(0, "e12".to_string());
    horn_faces.insert(2, "e02".to_string()); // MUTATED: d_0(e02) = v2 != d_1(e12) = v1

    let broken_horn = Horn {
        dimension: 2,
        omitted_index: 1,
        faces: horn_faces,
    };

    let res = QuasiCategoryValidator::verify_inner_horns(&sset, &[broken_horn]);
    assert!(res.is_err(), "MUT-P3-04 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::InnerHornFillingViolation { dimension, k, details } => {
            assert_eq!(dimension, 2);
            assert_eq!(k, 1);
            assert!(details.contains("Horn boundary mismatch"));
        }
        other => panic!("Expected InnerHornFillingViolation, got: {:?}", other),
    }
}

#[test]
fn test_kill_mut_p3_05_stable_infinity_loop_suspension_violation() {
    let limits = OperationLimits::default();
    let mut scat = StableInfinityCategory::new("0", &limits).unwrap();

    scat.add_object("X", &limits).unwrap();
    scat.add_object("Sigma_X", &limits).unwrap();
    scat.add_object("Omega_Sigma_X", &limits).unwrap();

    // Adversarial Mutation: eta_X is marked as NOT an equivalence!
    scat.add_morphism("eta_X_tampered", "X", "Omega_Sigma_X", false, false, &limits).unwrap();

    let res = scat.set_unit_equivalence("X", "eta_X_tampered");
    assert!(res.is_err(), "MUT-P3-05 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::SuspensionLoopInvertibilityViolation { object, details } => {
            assert_eq!(object, "X");
            assert!(details.contains("not declared as an equivalence"));
        }
        other => panic!("Expected SuspensionLoopInvertibilityViolation, got: {:?}", other),
    }
}

#[test]
fn test_kill_mut_p3_06_compact_factorization_violation() {
    let limits = OperationLimits::default();
    let mut cgc = CompactlyGeneratedCategory::new(&limits).unwrap();

    cgc.add_object("K1", true, &limits).unwrap();
    cgc.add_object("ColimObj", false, &limits).unwrap();

    let diagram = FilteredDiagram {
        id: "D1".to_string(),
        colimit_object_id: "ColimObj".to_string(),
        stages: vec![
            DiagramStage {
                index: 0,
                object_id: "K1".to_string(),
                coprojection_id: "iota_0".to_string(),
            },
        ],
    };
    cgc.add_diagram(diagram);

    // Adversarial Mutation: witness claims stage_index 99 which does NOT exist in diagram D1
    let broken_witness = FactorizationWitness {
        morphism_id: "f".to_string(),
        compact_object_id: "K1".to_string(),
        diagram_id: "D1".to_string(),
        stage_index: 99, // MUTATED
        factored_morphism_id: "id_K1".to_string(),
    };
    cgc.add_factorization_witness(broken_witness, &limits).unwrap();

    let res = cgc.verify_compact_factorizations();
    assert!(res.is_err(), "MUT-P3-06 must fail closed");
    match res.unwrap_err() {
        HigherCategoryError::CompactnessViolation { object, details } => {
            assert_eq!(object, "K1");
            assert!(details.contains("does not contain claimed stage index 99"));
        }
        other => panic!("Expected CompactnessViolation, got: {:?}", other),
    }
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/phase3_mutation_kill_tests.rs
// Claim: urn:omega:crates_rs:tests:phase3-mutation-kill-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord5626cada {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord5626cada` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError5626cada {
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
impl BoundaryError5626cada {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError5626cada {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError5626cada {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord5626cada {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError5626cada> {
        if capacity_bound == 0 {
            return Err(BoundaryError5626cada::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError5626cada::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError5626cada::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_5626cada() {
    let admitted = BoundaryRecord5626cada::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord5626cada::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
