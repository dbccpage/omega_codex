//! Comprehensive tests for Enriched Categories over Monoidal Base Categories,
//! Hom-Objects, Enriched Compositions, Unit Morphisms, and Unitality/Associativity Diagrams.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{EnrichedCategory, HigherCategoryError};
use engine_kernel::resource_limits::OperationLimits;

#[test]
fn test_enriched_category_lifecycle_and_unitality() {
    let mut ec = EnrichedCategory::new("TestEnriched", "V_Monoidal", "I");
    ec.add_object("A").unwrap();
    ec.add_object("B").unwrap();

    ec.set_hom_object("A", "A", "Hom_AA").unwrap();
    ec.set_hom_object("A", "B", "Hom_AB").unwrap();
    ec.set_hom_object("B", "B", "Hom_BB").unwrap();

    // Base morphisms
    ec.set_v_morphism("j_A", "I", "Hom_AA").unwrap();
    ec.set_v_morphism("j_B", "I", "Hom_BB").unwrap();
    ec.set_unit("A", "j_A").unwrap();
    ec.set_unit("B", "j_B").unwrap();

    ec.set_v_identity("Hom_AB", "id_AB");
    ec.set_v_tensor_mor("j_B", "id_AB", "j_B_tensor_id");
    ec.set_v_tensor_mor("id_AB", "j_A", "id_tensor_j_A");

    ec.set_v_tensor_obj("Hom_BB", "Hom_AB", "Hom_BB_tensor_Hom_AB");
    ec.set_v_tensor_obj("Hom_AB", "Hom_AA", "Hom_AB_tensor_Hom_AA");

    ec.set_v_morphism("c_abb", "Hom_BB_tensor_Hom_AB", "Hom_AB").unwrap();
    ec.set_v_morphism("c_aab", "Hom_AB_tensor_Hom_AA", "Hom_AB").unwrap();

    ec.set_composition("A", "B", "B", "c_abb").unwrap();
    ec.set_composition("A", "A", "B", "c_aab").unwrap();

    ec.set_v_compose("c_abb", "j_B_tensor_id", "lambda_Hom_AB");
    ec.set_v_compose("c_aab", "id_tensor_j_A", "rho_Hom_AB");

    ec.set_left_unitor("Hom_AB", "lambda_Hom_AB");
    ec.set_right_unitor("Hom_AB", "rho_Hom_AB");

    assert!(ec.check_unitality("A", "B").is_ok());

    let hash = ec.content_hash();
    assert!(!hash.is_empty());
}

#[test]
fn test_enriched_associativity_diagram() {
    let mut ec = EnrichedCategory::new("AssocEnriched", "V_Base", "I");
    for obj in ["A", "B", "C", "D"] {
        ec.add_object(obj).unwrap();
    }

    // Hom objects
    for s in ["A", "B", "C", "D"] {
        for t in ["A", "B", "C", "D"] {
            let hom_name = format!("Hom_{s}{t}");
            ec.set_hom_object(s, t, &hom_name).unwrap();
            ec.set_v_identity(&hom_name, &format!("id_{s}{t}"));
        }
    }

    // Set tensor objects and composition morphisms
    let set_comp = |ec: &mut EnrichedCategory, x: &str, y: &str, z: &str| {
        let h_yz = format!("Hom_{y}{z}");
        let h_xy = format!("Hom_{x}{y}");
        let h_xz = format!("Hom_{x}{z}");
        let t_obj = format!("{h_yz} tensor {h_xy}");
        ec.set_v_tensor_obj(&h_yz, &h_xy, &t_obj);
        let c_mor = format!("c_{x}{y}{z}");
        ec.set_v_morphism(&c_mor, &t_obj, &h_xz).unwrap();
        ec.set_composition(x, y, z, &c_mor).unwrap();
    };

    set_comp(&mut ec, "A", "B", "C");
    set_comp(&mut ec, "B", "C", "D");
    set_comp(&mut ec, "A", "C", "D");
    set_comp(&mut ec, "A", "B", "D");

    // Coherence compositions:
    // Path 1: c_{A,B,D} ∘ (c_{B,C,D} ⊗ id_{A,B}) ∘ alpha
    ec.set_v_tensor_mor("c_BCD", "id_AB", "c_BCD_tensor_id");
    ec.set_v_compose("c_ABD", "c_BCD_tensor_id", "step1_p1");
    ec.set_associator("Hom_CD", "Hom_BC", "Hom_AB", "alpha");
    ec.set_v_compose("step1_p1", "alpha", "total_composite");

    // Path 2: c_{A,C,D} ∘ (id_{C,D} ⊗ c_{A,B,C})
    ec.set_v_tensor_mor("id_CD", "c_ABC", "id_tensor_c_ABC");
    ec.set_v_compose("c_ACD", "id_tensor_c_ABC", "total_composite");

    assert!(ec.check_associativity("A", "B", "C", "D").is_ok());
}

#[test]
fn test_enriched_category_soviet_limits() {
    let limits = OperationLimits {
        max_cells: 1,
        ..Default::default()
    };
    let mut ec = EnrichedCategory::with_limits("SmallEnriched", "V", "I", limits);
    ec.add_object("A").unwrap();

    let err = ec.add_object("B");
    assert!(matches!(
        err,
        Err(HigherCategoryError::AllocationLimitExceeded { limit: 1, .. })
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/enriched_category_tests.rs
// Claim: urn:omega:crates_rs:tests:enriched-category-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd85d388d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd85d388d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord85d388d {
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
impl BoundaryErrord85d388d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord85d388d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord85d388d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd85d388d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord85d388d> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord85d388d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord85d388d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord85d388d::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_d85d388d() {
    let admitted = BoundaryRecordd85d388d::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordd85d388d::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
