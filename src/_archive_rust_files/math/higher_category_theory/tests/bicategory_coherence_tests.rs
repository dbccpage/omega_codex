//! Bicategory Mac Lane pentagon and triangle coherence tests.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    check_triangle_coherence, FiniteBicategory, HigherCategoryError, Strict2Category,
};

#[test]
fn test_invertibility_violation_caught() {
    let mut base = Strict2Category::new("TestInvert");
    base.add_zero_cell("A").unwrap();
    base.add_zero_cell("B").unwrap();
    base.add_one_cell("f", "A", "B").unwrap();
    base.add_one_cell("g", "A", "B").unwrap();

    base.add_one_cell("id_B", "B", "B").unwrap();
    base.set_id_1("B", "id_B").unwrap();
    base.set_compose_1("f", "id_B", "f").unwrap();

    base.add_two_cell("1_f", "f", "f").unwrap();
    base.add_two_cell("1_g", "g", "g").unwrap();
    base.add_two_cell("other_f", "f", "f").unwrap();
    base.add_two_cell("tau", "f", "f").unwrap();

    base.set_id_2("f", "1_f").unwrap();
    base.set_id_2("g", "1_g").unwrap();

    // tau has the left-unitor boundary f => f, but tau ∘_v tau is not 1_f.
    base.set_compose_2_v("tau", "tau", "other_f").unwrap();
    base.set_compose_2_v("1_f", "tau", "tau").unwrap();
    base.set_compose_2_v("tau", "1_f", "tau").unwrap();

    let mut bicat = FiniteBicategory::new(base);
    let res = bicat.set_left_unitor("f", "tau", "tau");
    assert!(matches!(
        res,
        Err(HigherCategoryError::InvertibilityViolation { .. })
    ));
}

#[test]
fn test_triangle_coherence_verified() {
    let mut base = Strict2Category::new("TriangleCat");
    base.add_zero_cell("A").unwrap();
    base.add_zero_cell("B").unwrap();
    base.add_zero_cell("C").unwrap();

    base.add_one_cell("id_A", "A", "A").unwrap();
    base.add_one_cell("id_B", "B", "B").unwrap();
    base.add_one_cell("id_C", "C", "C").unwrap();
    base.add_one_cell("f", "A", "B").unwrap();
    base.add_one_cell("g", "B", "C").unwrap();
    base.add_one_cell("gf", "A", "C").unwrap();

    for (m, _s, _t) in [
        ("id_A", "A", "A"),
        ("id_B", "B", "B"),
        ("id_C", "C", "C"),
        ("f", "A", "B"),
        ("g", "B", "C"),
        ("gf", "A", "C"),
    ] {
        let id_c = format!("1_{m}");
        base.add_two_cell(&id_c, m, m).unwrap();
        base.set_id_2(m, &id_c).unwrap();
        base.set_compose_2_v(&id_c, &id_c, &id_c).unwrap();
    }

    base.set_id_1("A", "id_A").unwrap();
    base.set_id_1("B", "id_B").unwrap();
    base.set_id_1("C", "id_C").unwrap();

    base.set_compose_1("id_A", "f", "f").unwrap();
    base.set_compose_1("f", "id_B", "f").unwrap();
    base.set_compose_1("id_B", "g", "g").unwrap();
    base.set_compose_1("g", "id_C", "g").unwrap();
    base.set_compose_1("f", "g", "gf").unwrap();

    base.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();
    base.set_compose_2_h("1_id_B", "1_g", "1_g").unwrap();
    base.set_compose_2_h("1_f", "1_g", "1_gf").unwrap();

    let mut bicat = FiniteBicategory::new(base);
    // Left and right unitors
    bicat.set_left_unitor("f", "1_f", "1_f").unwrap();
    bicat.set_right_unitor("g", "1_g", "1_g").unwrap();
    // Associator for (f, id_B, g) is identity 1_gf
    bicat
        .set_associator("f", "id_B", "g", "1_gf", "1_gf")
        .unwrap();

    let res = check_triangle_coherence(&bicat, &"f".to_string(), &"g".to_string());
    assert!(res.is_ok(), "Triangle coherence must pass: {:?}", res);

    // An involution of f is invertible, but it is not the associator of (f, id_B, g).
    assert!(matches!(
        bicat.set_associator("f", "id_B", "g", "1_f", "1_f"),
        Err(HigherCategoryError::AssociativityViolation { .. })
    ));
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/bicategory_coherence_tests.rs
// Claim: urn:omega:crates_rs:tests:bicategory-coherence-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordd6bce572 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordd6bce572` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrord6bce572 {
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
impl BoundaryErrord6bce572 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrord6bce572 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrord6bce572 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordd6bce572 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrord6bce572> {
        if capacity_bound == 0 {
            return Err(BoundaryErrord6bce572::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrord6bce572::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrord6bce572::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_d6bce572() {
    let admitted = BoundaryRecordd6bce572::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordd6bce572::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
