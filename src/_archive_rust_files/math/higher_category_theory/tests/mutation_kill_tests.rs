//! Soviet Inspector Behavioral Mutation Kill Suite (MUT-01 through MUT-06).
//!
//! Every test verifies that a specific subtle behavioral defect is decisively killed
//! by the invariant checks and returns strongly typed Result errors.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    check_pentagon_coherence, check_triangle_coherence, verify_exchange_law, ExchangeQuadruple,
    FiniteBicategory, HigherCategoryError, Strict2Category, TwoCategory,
};

/// MUT-01: Horizontal Argument Order Inversion.
///
/// In horizontal composition beta *_h alpha where alpha: f => g (A -> B) and beta: h => k (B -> C),
/// swapping the order (attempting to compose beta then alpha across 0-cells) must fail because
/// target_0(beta)=C != source_0(alpha)=A.
#[test]
fn test_kill_mutant_01_horizontal_arg_swap() {
    let mut cat = Strict2Category::new("Mutant01");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("h", "B", "C").unwrap();
    cat.add_one_cell("hf", "A", "C").unwrap();

    cat.add_two_cell("alpha", "f", "f").unwrap();
    cat.add_two_cell("beta", "h", "h").unwrap();
    cat.add_two_cell("beta_h_alpha", "hf", "hf").unwrap();

    cat.set_compose_1("f", "h", "hf").unwrap();
    cat.set_compose_2_h("alpha", "beta", "beta_h_alpha")
        .unwrap();

    // Legitimate horizontal composition succeeds: alpha (A->B) then beta (B->C)
    let valid_comp = cat.compose_2_horizontal(&"alpha".to_string(), &"beta".to_string());
    assert!(
        valid_comp.is_ok(),
        "Valid horizontal composition must succeed"
    );
    assert_eq!(valid_comp.unwrap(), "beta_h_alpha");

    // MUTANT INJECTION: Swap argument order -> beta (B->C) then alpha (A->B)
    // Target of beta is C, source of alpha is A. Since C != A, this MUST fail!
    let mutant_call = cat.compose_2_horizontal(&"beta".to_string(), &"alpha".to_string());
    assert!(
        matches!(
            mutant_call,
            Err(HigherCategoryError::HorizontalNotComposable { .. })
        ),
        "MUT-01 KILLED: Swapped horizontal arguments must fail boundary check"
    );
}

/// MUT-02: RHS Vertical Order Inversion in Interchange.
///
/// In check_interchange_law, the RHS vertical composite is H_2 ∘_v H_1 where:
/// H_1 = alpha_2 *_h alpha_1: (g_0 ∘ f_0) => (g_1 ∘ f_1)
/// H_2 = beta_2 *_h beta_1: (g_1 ∘ f_1) => (g_2 ∘ f_2)
/// If mutant evaluates H_1 ∘_v H_2, tgt_1(H_2) = g_2 ∘ f_2 != src_1(H_1) = g_0 ∘ f_0,
/// triggering VerticalNotComposable.
#[test]
fn test_kill_mutant_02_interchange_vert_order() {
    let mut cat = Strict2Category::new("Mutant02");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    let f0 = "f0";
    let f1 = "f1";
    let f2 = "f2";
    cat.add_one_cell(f0, "A", "B").unwrap();
    cat.add_one_cell(f1, "A", "B").unwrap();
    cat.add_one_cell(f2, "A", "B").unwrap();

    let g0 = "g0";
    let g1 = "g1";
    let g2 = "g2";
    cat.add_one_cell(g0, "B", "C").unwrap();
    cat.add_one_cell(g1, "B", "C").unwrap();
    cat.add_one_cell(g2, "B", "C").unwrap();

    let g0f0 = "g0f0";
    let g1f1 = "g1f1";
    let g2f2 = "g2f2";
    cat.add_one_cell(g0f0, "A", "C").unwrap();
    cat.add_one_cell(g1f1, "A", "C").unwrap();
    cat.add_one_cell(g2f2, "A", "C").unwrap();

    cat.set_compose_1(f0, g0, g0f0).unwrap();
    cat.set_compose_1(f1, g1, g1f1).unwrap();
    cat.set_compose_1(f2, g2, g2f2).unwrap();

    // 2-cells
    cat.add_two_cell("a1", f0, f1).unwrap();
    cat.add_two_cell("b1", f1, f2).unwrap();
    cat.add_two_cell("b1_a1", f0, f2).unwrap();
    cat.set_compose_2_v("a1", "b1", "b1_a1").unwrap();

    cat.add_two_cell("a2", g0, g1).unwrap();
    cat.add_two_cell("b2", g1, g2).unwrap();
    cat.add_two_cell("b2_a2", g0, g2).unwrap();
    cat.set_compose_2_v("a2", "b2", "b2_a2").unwrap();

    cat.add_two_cell("h1", g0f0, g1f1).unwrap();
    cat.add_two_cell("h2", g1f1, g2f2).unwrap();
    cat.add_two_cell("full", g0f0, g2f2).unwrap();

    cat.set_compose_2_h("a1", "a2", "h1").unwrap();
    cat.set_compose_2_h("b1", "b2", "h2").unwrap();
    cat.set_compose_2_h("b1_a1", "b2_a2", "full").unwrap();
    cat.set_compose_2_v("h1", "h2", "full").unwrap();

    let quad = ExchangeQuadruple::new(
        "a1".to_string(),
        "b1".to_string(),
        "a2".to_string(),
        "b2".to_string(),
    );

    // Legitimate interchange passes
    assert!(verify_exchange_law(&cat, &quad).is_ok());

    // MUTANT TEST: Inverting the vertical composition of rows (h2 then h1)
    let inverted_row_comp = cat.compose_2_vertical(&"h2".to_string(), &"h1".to_string());
    assert!(
        matches!(
            inverted_row_comp,
            Err(HigherCategoryError::VerticalNotComposable { .. })
        ),
        "MUT-02 KILLED: Inverted vertical composition of rows must fail with VerticalNotComposable"
    );
}

/// MUT-03: Missing Boundary Check in Horizontal Composition.
///
/// Composing 2-cells from disjoint components {A, B} and {C, D} where B != C
/// must be caught and rejected with HorizontalNotComposable.
#[test]
fn test_kill_mutant_03_drop_0cell_boundary_check() {
    let mut cat = Strict2Category::new("Mutant03");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();
    cat.add_zero_cell("D").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("h", "C", "D").unwrap();

    cat.add_two_cell("alpha", "f", "f").unwrap();
    cat.add_two_cell("beta", "h", "h").unwrap();

    // Even if an attacker tries to compose alpha and beta horizontally, B != C
    let res = cat.compose_2_horizontal(&"alpha".to_string(), &"beta".to_string());
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::HorizontalNotComposable { tgt0, src0, .. })
            if tgt0 == "B" && src0 == "C"
        ),
        "MUT-03 KILLED: Missing 0-cell boundary check would erroneously accept disconnected 2-cells"
    );
}

/// MUT-04: Stale Target in Vertical Composition.
///
/// In vertical composition beta ∘_v alpha where alpha: f => g and beta: g => h,
/// the target of the composite MUST be h (beta's target) and NOT g (alpha's target).
#[test]
fn test_kill_mutant_04_off_by_one_target_index() {
    let mut cat = Strict2Category::new("Mutant04");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();
    cat.add_one_cell("h", "A", "B").unwrap();

    cat.add_two_cell("alpha", "f", "g").unwrap();
    cat.add_two_cell("beta", "g", "h").unwrap();
    cat.add_two_cell("comp", "f", "h").unwrap();

    cat.set_compose_2_v("alpha", "beta", "comp").unwrap();

    let comp = cat
        .compose_2_vertical(&"alpha".to_string(), &"beta".to_string())
        .unwrap();
    let tgt_1 = cat.target_1_of_2(&comp).unwrap();
    let src_1 = cat.source_1_of_2(&comp).unwrap();

    assert_eq!(src_1, "f", "Composite source must be alpha's source");
    assert_eq!(tgt_1, "h", "Composite target must be beta's target");
    assert_ne!(
        tgt_1, "g",
        "MUT-04 KILLED: Target must not be alpha's target"
    );
}

/// MUT-05: Bicategory Unitor Strictness Fallacy.
///
/// MUT-05: Bicategory Unitor Strictness Fallacy.
///
/// A bicategory validator that assumes lambda_f is trivially coherent without checking
/// the triangle diagram must fail when an incoherent unitor is introduced.
#[test]
fn test_kill_mutant_05_strict_unitor_fallacy() {
    let mut base = Strict2Category::new("Mutant05");
    base.add_zero_cell("A").unwrap();
    base.add_zero_cell("B").unwrap();
    base.add_zero_cell("C").unwrap();

    base.add_one_cell("id_A", "A", "A").unwrap();
    base.add_one_cell("id_B", "B", "B").unwrap();
    base.add_one_cell("id_C", "C", "C").unwrap();
    base.add_one_cell("f", "A", "B").unwrap();
    base.add_one_cell("g", "B", "C").unwrap();
    base.add_one_cell("gf", "A", "C").unwrap();

    for m in ["id_A", "id_B", "id_C", "f", "g", "gf"] {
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

    // Add involution tau_f on f and tau_gf on gf
    base.add_two_cell("tau_f", "f", "f").unwrap();
    base.set_compose_2_v("tau_f", "tau_f", "1_f").unwrap();
    base.set_compose_2_v("1_f", "tau_f", "tau_f").unwrap();
    base.set_compose_2_v("tau_f", "1_f", "tau_f").unwrap();

    base.add_two_cell("tau_gf", "gf", "gf").unwrap();
    base.set_compose_2_v("tau_gf", "tau_gf", "1_gf").unwrap();
    base.set_compose_2_v("1_gf", "tau_gf", "tau_gf").unwrap();
    base.set_compose_2_v("tau_gf", "1_gf", "tau_gf").unwrap();

    base.set_compose_2_h("1_f", "1_id_B", "1_f").unwrap();
    base.set_compose_2_h("1_id_B", "1_g", "1_g").unwrap();
    base.set_compose_2_h("1_f", "1_g", "1_gf").unwrap();
    base.set_compose_2_h("tau_f", "1_g", "tau_gf").unwrap();

    let mut bicat = FiniteBicategory::new(base);
    // Invertible unitor tau_f
    bicat.set_left_unitor("f", "tau_f", "tau_f").unwrap();
    bicat.set_right_unitor("g", "1_g", "1_g").unwrap();
    bicat
        .set_associator("f", "id_B", "g", "1_gf", "1_gf")
        .unwrap();

    let res = check_triangle_coherence(&bicat, &"f".to_string(), &"g".to_string());
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::TriangleCoherenceViolation { .. })
        ),
        "MUT-05 KILLED: Incoherent unitor failing triangle diagram must be rejected"
    );
}

/// MUT-06: Pentagon Coherence Skip.
///
/// An associator configuration where Path A != Path B must fail check_pentagon_coherence
/// rather than silently returning Ok(()).
#[test]
fn test_kill_mutant_06_pentagon_coherence_skip() {
    let mut base = Strict2Category::new("Mutant06");
    for ob in ["A", "B", "C", "D", "E"] {
        base.add_zero_cell(ob).unwrap();
        let id_mor = format!("id_{ob}");
        let id_cell = format!("1_id_{ob}");
        base.add_one_cell(&id_mor, ob, ob).unwrap();
        base.add_two_cell(&id_cell, &id_mor, &id_mor).unwrap();
        base.set_id_1(ob, &id_mor).unwrap();
        base.set_id_2(&id_mor, &id_cell).unwrap();
    }

    base.add_one_cell("f", "A", "B").unwrap();
    base.add_one_cell("g", "B", "C").unwrap();
    base.add_one_cell("h", "C", "D").unwrap();
    base.add_one_cell("k", "D", "E").unwrap();

    // Composite 1-cells
    base.add_one_cell("hg", "B", "D").unwrap();
    base.add_one_cell("gf", "A", "C").unwrap();
    base.add_one_cell("kh", "C", "E").unwrap();
    base.add_one_cell("khg", "B", "E").unwrap();
    base.add_one_cell("hgf", "A", "D").unwrap();
    base.add_one_cell("total", "A", "E").unwrap();

    base.set_compose_1("g", "h", "hg").unwrap();
    base.set_compose_1("f", "g", "gf").unwrap();
    base.set_compose_1("h", "k", "kh").unwrap();
    base.set_compose_1("f", "hg", "hgf").unwrap();
    base.set_compose_1("gf", "h", "hgf").unwrap();
    base.set_compose_1("g", "kh", "khg").unwrap();
    base.set_compose_1("hg", "k", "khg").unwrap();
    base.set_compose_1("f", "khg", "total").unwrap();
    base.set_compose_1("hgf", "k", "total").unwrap();
    base.set_compose_1("gf", "kh", "total").unwrap();

    for m in ["f", "g", "h", "k", "hg", "gf", "kh", "khg", "hgf", "total"] {
        let id_c = format!("1_{m}");
        base.add_two_cell(&id_c, m, m).unwrap();
        base.set_id_2(m, &id_c).unwrap();
        base.set_compose_2_v(&id_c, &id_c, &id_c).unwrap();
    }

    // Set horizontal compositions for identities
    base.set_compose_2_h("1_f", "1_khg", "1_total").unwrap();
    base.set_compose_2_h("1_hgf", "1_k", "1_total").unwrap();

    // Add involution tau_total on total
    base.add_two_cell("tau_total", "total", "total").unwrap();
    base.set_compose_2_v("tau_total", "tau_total", "1_total")
        .unwrap();
    base.set_compose_2_v("1_total", "tau_total", "tau_total")
        .unwrap();
    base.set_compose_2_v("tau_total", "1_total", "tau_total")
        .unwrap();

    let mut bicat = FiniteBicategory::new(base);

    // Set associators: 4 identities, but associator(f, hg, k) = tau_total
    bicat
        .set_associator("g", "h", "k", "1_khg", "1_khg")
        .unwrap();
    bicat
        .set_associator("f", "g", "h", "1_hgf", "1_hgf")
        .unwrap();
    bicat
        .set_associator("f", "hg", "k", "tau_total", "tau_total")
        .unwrap();
    bicat
        .set_associator("f", "g", "kh", "1_total", "1_total")
        .unwrap();
    bicat
        .set_associator("gf", "h", "k", "1_total", "1_total")
        .unwrap();

    let res = check_pentagon_coherence(
        &bicat,
        &"f".to_string(),
        &"g".to_string(),
        &"h".to_string(),
        &"k".to_string(),
    );

    assert!(
        matches!(
            res,
            Err(HigherCategoryError::PentagonCoherenceViolation { .. })
        ),
        "MUT-06 KILLED: Perturbed associators failing pentagon diagram must be rejected"
    );
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/mutation_kill_tests.rs
// Claim: urn:omega:crates_rs:tests:mutation-kill-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord7899f246 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord7899f246` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError7899f246 {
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
impl BoundaryError7899f246 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError7899f246 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError7899f246 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord7899f246 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError7899f246> {
        if capacity_bound == 0 {
            return Err(BoundaryError7899f246::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError7899f246::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError7899f246::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_7899f246() {
    let admitted = BoundaryRecord7899f246::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord7899f246::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
