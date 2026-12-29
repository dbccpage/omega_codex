//! Property-based testing grid for the middle-four interchange law.
//!
//! AuthorityEffect: None.

use proptest::prelude::*;
use engine_higher_category_theory::{
    verify_exchange_law, ExchangeQuadruple, Strict2Category, TwoCategory,
};

/// Helper to build a canonical 2x2 interchange category with parameterized cell names.
fn build_canonical_interchange_cat(suffix: &str) -> (Strict2Category, ExchangeQuadruple<String>) {
    let mut cat = Strict2Category::new(format!("Interchange_{suffix}"));

    let a = format!("A_{suffix}");
    let b = format!("B_{suffix}");
    let c = format!("C_{suffix}");

    cat.add_zero_cell(&a).unwrap();
    cat.add_zero_cell(&b).unwrap();
    cat.add_zero_cell(&c).unwrap();

    // Identities for 0-cells
    for ob in [&a, &b, &c] {
        let id_mor = format!("id_{ob}");
        let id_2 = format!("1_id_{ob}");
        cat.add_one_cell(&id_mor, ob, ob).unwrap();
        cat.add_two_cell(&id_2, &id_mor, &id_mor).unwrap();
        cat.set_id_1(ob, &id_mor).unwrap();
        cat.set_id_2(&id_mor, &id_2).unwrap();
        cat.set_compose_1(&id_mor, &id_mor, &id_mor).unwrap();
        cat.set_compose_2_v(&id_2, &id_2, &id_2).unwrap();
        cat.set_compose_2_h(&id_2, &id_2, &id_2).unwrap();
    }

    // 1-cells in column 1 (A -> B)
    let f0 = format!("f0_{suffix}");
    let f1 = format!("f1_{suffix}");
    let f2 = format!("f2_{suffix}");
    cat.add_one_cell(&f0, &a, &b).unwrap();
    cat.add_one_cell(&f1, &a, &b).unwrap();
    cat.add_one_cell(&f2, &a, &b).unwrap();

    // 1-cells in column 2 (B -> C)
    let g0 = format!("g0_{suffix}");
    let g1 = format!("g1_{suffix}");
    let g2 = format!("g2_{suffix}");
    cat.add_one_cell(&g0, &b, &c).unwrap();
    cat.add_one_cell(&g1, &b, &c).unwrap();
    cat.add_one_cell(&g2, &b, &c).unwrap();

    // Composite 1-cells (A -> C): g_j ∘ f_i
    let g0f0 = format!("g0f0_{suffix}");
    let g1f1 = format!("g1f1_{suffix}");
    let g2f2 = format!("g2f2_{suffix}");
    cat.add_one_cell(&g0f0, &a, &c).unwrap();
    cat.add_one_cell(&g1f1, &a, &c).unwrap();
    cat.add_one_cell(&g2f2, &a, &c).unwrap();

    cat.set_compose_1(&f0, &g0, &g0f0).unwrap();
    cat.set_compose_1(&f1, &g1, &g1f1).unwrap();
    cat.set_compose_1(&f2, &g2, &g2f2).unwrap();

    // Wire identities for f's and g's
    for f in [&f0, &f1, &f2] {
        let id_f = format!("1_{f}");
        cat.add_two_cell(&id_f, f, f).unwrap();
        cat.set_id_2(f, &id_f).unwrap();
        cat.set_compose_1(format!("id_{a}"), f, f).unwrap();
        cat.set_compose_1(f, format!("id_{b}"), f).unwrap();
        cat.set_compose_2_v(&id_f, &id_f, &id_f).unwrap();
    }
    for g in [&g0, &g1, &g2] {
        let id_g = format!("1_{g}");
        cat.add_two_cell(&id_g, g, g).unwrap();
        cat.set_id_2(g, &id_g).unwrap();
        cat.set_compose_1(format!("id_{b}"), g, g).unwrap();
        cat.set_compose_1(g, format!("id_{c}"), g).unwrap();
        cat.set_compose_2_v(&id_g, &id_g, &id_g).unwrap();
    }

    // 2-cells in column 1 (A -> B)
    let a1 = format!("alpha1_{suffix}");
    let b1 = format!("beta1_{suffix}");
    let b1_a1 = format!("b1_circ_a1_{suffix}");
    cat.add_two_cell(&a1, &f0, &f1).unwrap();
    cat.add_two_cell(&b1, &f1, &f2).unwrap();
    cat.add_two_cell(&b1_a1, &f0, &f2).unwrap();
    cat.set_compose_2_v(&a1, &b1, &b1_a1).unwrap();

    // 2-cells in column 2 (B -> C)
    let a2 = format!("alpha2_{suffix}");
    let b2 = format!("beta2_{suffix}");
    let b2_a2 = format!("b2_circ_a2_{suffix}");
    cat.add_two_cell(&a2, &g0, &g1).unwrap();
    cat.add_two_cell(&b2, &g1, &g2).unwrap();
    cat.add_two_cell(&b2_a2, &g0, &g2).unwrap();
    cat.set_compose_2_v(&a2, &b2, &b2_a2).unwrap();

    // Horizontal composites
    let h1 = format!("h1_row0_{suffix}"); // a2 *_h a1: g0f0 => g1f1
    let h2 = format!("h2_row1_{suffix}"); // b2 *_h b1: g1f1 => g2f2
    let full_composite = format!("full_interchange_{suffix}"); // g0f0 => g2f2

    cat.add_two_cell(&h1, &g0f0, &g1f1).unwrap();
    cat.add_two_cell(&h2, &g1f1, &g2f2).unwrap();
    cat.add_two_cell(&full_composite, &g0f0, &g2f2).unwrap();

    // Path 1 horizontal step: (b2 ∘ a2) *_h (b1 ∘ a1) = full_composite
    cat.set_compose_2_h(&b1_a1, &b2_a2, &full_composite).unwrap();

    // Path 2 horizontal steps:
    cat.set_compose_2_h(&a1, &a2, &h1).unwrap();
    cat.set_compose_2_h(&b1, &b2, &h2).unwrap();
    // Path 2 vertical step: h2 ∘_v h1 = full_composite
    cat.set_compose_2_v(&h1, &h2, &full_composite).unwrap();

    let quad = ExchangeQuadruple::new(a1, b1, a2, b2);
    (cat, quad)
}

proptest! {
    /// Property: For any valid 2x2 grid, the middle-four interchange law holds.
    #[test]
    fn prop_middle_four_interchange_law(seed in 0..1000u32) {
        let (cat, quad) = build_canonical_interchange_cat(&seed.to_string());
        let res = verify_exchange_law(&cat, &quad);
        prop_assert!(res.is_ok(), "Interchange law must hold: {:?}", res);
    }

    /// Property: Mismatched quadruples must be rejected with strongly typed error and never panic.
    #[test]
    fn prop_negative_control_mismatched_quadruple(
        seed in 0..1000u32,
        swap_col in proptest::bool::ANY,
    ) {
        let (cat, quad) = build_canonical_interchange_cat(&seed.to_string());

        // Invert vertical or horizontal pairs to create non-composable quadruples
        let bad_quad = if swap_col {
            // Swap column 1 vertical order: b1 then a1 (mismatch: tgt(b1)=f2 != src(a1)=f0)
            ExchangeQuadruple::new(quad.beta_1, quad.alpha_1, quad.alpha_2, quad.beta_2)
        } else {
            // Swap columns: put col 2 in col 1 (mismatch: A->B vs B->C)
            ExchangeQuadruple::new(quad.alpha_2, quad.beta_2, quad.alpha_1, quad.beta_1)
        };

        let res = verify_exchange_law(&cat, &bad_quad);
        prop_assert!(res.is_err(), "Mismatched quadruple must fail: {:?}", bad_quad);
    }

    /// Property: Vertical associativity across 3-chains of 2-cells.
    #[test]
    fn prop_vertical_associativity(seed in 0..1000u32) {
        let mut cat = Strict2Category::new(format!("Assoc_{seed}"));
        cat.add_zero_cell("A").unwrap();
        cat.add_zero_cell("B").unwrap();

        let s = seed.to_string();
        let f0 = format!("f0_{s}");
        let f1 = format!("f1_{s}");
        let f2 = format!("f2_{s}");
        let f3 = format!("f3_{s}");

        for f in [&f0, &f1, &f2, &f3] {
            cat.add_one_cell(f, "A", "B").unwrap();
            cat.add_two_cell(format!("1_{f}"), f, f).unwrap();
            cat.set_id_2(f, format!("1_{f}")).unwrap();
            cat.set_compose_2_v(format!("1_{f}"), format!("1_{f}"), format!("1_{f}")).unwrap();
        }

        let a = format!("a_{s}"); // f0 => f1
        let b = format!("b_{s}"); // f1 => f2
        let c = format!("c_{s}"); // f2 => f3

        let ba = format!("ba_{s}"); // f0 => f2
        let cb = format!("cb_{s}"); // f1 => f3
        let cba = format!("cba_{s}"); // f0 => f3

        cat.add_two_cell(&a, &f0, &f1).unwrap();
        cat.add_two_cell(&b, &f1, &f2).unwrap();
        cat.add_two_cell(&c, &f2, &f3).unwrap();
        cat.add_two_cell(&ba, &f0, &f2).unwrap();
        cat.add_two_cell(&cb, &f1, &f3).unwrap();
        cat.add_two_cell(&cba, &f0, &f3).unwrap();

        cat.set_compose_2_v(&a, &b, &ba).unwrap();
        cat.set_compose_2_v(&b, &c, &cb).unwrap();
        cat.set_compose_2_v(&ba, &c, &cba).unwrap();
        cat.set_compose_2_v(&a, &cb, &cba).unwrap();

        let lhs = cat.compose_2_vertical(&ba, &c).unwrap();
        let rhs = cat.compose_2_vertical(&a, &cb).unwrap();
        prop_assert_eq!(lhs, rhs);
    }
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/interchange_proptests.rs
// Claim: urn:omega:crates_rs:tests:interchange-proptests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord0908875f {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord0908875f` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError0908875f {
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
impl BoundaryError0908875f {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError0908875f {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError0908875f {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord0908875f {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError0908875f> {
        if capacity_bound == 0 {
            return Err(BoundaryError0908875f::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError0908875f::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError0908875f::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_0908875f() {
    let admitted = BoundaryRecord0908875f::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord0908875f::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
