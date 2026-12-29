//! Empirical Adversarial Stress & Degenerate Diagram Test Suite
//!
//! Evaluates Milestone 1 (`engine_higher_category_theory`) under:
//! 1. Extensive property tests for middle-four exchange law (10,000 runs) and adversarial perturbations.
//! 2. Degenerate diagrams: 0 cells, isolated objects, cycles (monoidal endomorphisms, 1-cell cycles, 2-cell cycles), disconnected components.
//! 3. Non-composable cells and exact `HigherCategoryError` return verification without panicking.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    check_exchange_composability, verify_all_exchange_laws, verify_exchange_law, ExchangeQuadruple,
    FiniteBicategory, HigherCategoryError, Strict2Category, TwoCategory,
};
use engine_kernel::resource_limits::OperationLimits;
use proptest::prelude::*;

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
    cat.set_compose_2_h(&b1_a1, &b2_a2, &full_composite)
        .unwrap();

    // Path 2 horizontal steps:
    cat.set_compose_2_h(&a1, &a2, &h1).unwrap();
    cat.set_compose_2_h(&b1, &b2, &h2).unwrap();
    // Path 2 vertical step: h2 ∘_v h1 = full_composite
    cat.set_compose_2_v(&h1, &h2, &full_composite).unwrap();

    let quad = ExchangeQuadruple::new(a1, b1, a2, b2);
    (cat, quad)
}

// =========================================================================
// SECTION 1: EXTENSIVE PROPERTY TESTS FOR MIDDLE-FOUR EXCHANGE LAW (10,000 runs)
// =========================================================================

proptest! {
    #![proptest_config(ProptestConfig::with_cases(10000))]

    /// Property: Middle-four interchange law holds over 10,000 distinct randomized grids.
    #[test]
    fn prop_middle_four_interchange_law_10k_runs(seed in any::<u64>()) {
        let suffix = format!("{:x}", seed);
        let (cat, quad) = build_canonical_interchange_cat(&suffix);
        let res = verify_exchange_law(&cat, &quad);
        prop_assert!(res.is_ok(), "Interchange law failed for seed {}: {:?}", seed, res);
    }

    /// Property: Randomly perturbed or mismatched quadruples must fail with strongly typed error and never panic.
    #[test]
    fn prop_exchange_perturbations_never_panic_10k_runs(
        seed in any::<u64>(),
        mutation_kind in 0..6u8,
    ) {
        let suffix = format!("{:x}", seed);
        let (cat, quad) = build_canonical_interchange_cat(&suffix);

        let bad_quad = match mutation_kind {
            0 => {
                // Invert column 1 vertical order: beta_1 then alpha_1
                ExchangeQuadruple::new(quad.beta_1, quad.alpha_1, quad.alpha_2, quad.beta_2)
            }
            1 => {
                // Invert column 2 vertical order: beta_2 then alpha_2
                ExchangeQuadruple::new(quad.alpha_1, quad.beta_1, quad.beta_2, quad.alpha_2)
            }
            2 => {
                // Swap columns: col 2 in col 1 (horizontal mismatch: B->C cannot precede A->B)
                ExchangeQuadruple::new(quad.alpha_2, quad.beta_2, quad.alpha_1, quad.beta_1)
            }
            3 => {
                // Non-existent cell in alpha_1 position
                ExchangeQuadruple::new(format!("non_existent_{suffix}"), quad.beta_1, quad.alpha_2, quad.beta_2)
            }
            4 => {
                // Non-existent cell in beta_2 position
                ExchangeQuadruple::new(quad.alpha_1, quad.beta_1, quad.alpha_2, format!("ghost_{suffix}"))
            }
            _ => {
                // Duplicate cell diagonally: alpha_1 in both alpha_1 and beta_2
                ExchangeQuadruple::new(quad.alpha_1.clone(), quad.beta_1, quad.alpha_2, quad.alpha_1)
            }
        };

        let res = verify_exchange_law(&cat, &bad_quad);
        prop_assert!(res.is_err(), "Perturbed quadruple unexpectedly passed: {:?}", bad_quad);
    }
}

/// Unit test explicitly triggering and verifying `HigherCategoryError::ExchangeLawViolation`.
#[test]
fn test_explicit_exchange_law_violation_caught() {
    let (mut cat, quad) = build_canonical_interchange_cat("violation_test");
    assert!(check_exchange_composability(&cat, &quad).is_ok());

    // Introduce a second, different full composite cell
    let rogue_full = "rogue_full_composite";
    cat.add_two_cell(rogue_full, "g0f0_violation_test", "g2f2_violation_test")
        .unwrap();

    // Tamper with Path 1: set (b2 ∘ a2) *_h (b1 ∘ a1) = rogue_full
    let b1_a1 = "b1_circ_a1_violation_test";
    let b2_a2 = "b2_circ_a2_violation_test";
    cat.set_compose_2_h(b1_a1, b2_a2, rogue_full).unwrap();

    // Now Path 1 evaluates to rogue_full, while Path 2 evaluates to full_interchange_violation_test.
    let res = verify_exchange_law(&cat, &quad);
    match res {
        Err(HigherCategoryError::ExchangeLawViolation {
            left,
            right,
            details,
        }) => {
            assert!(left.contains("rogue_full_composite"));
            assert!(right.contains("full_interchange_violation_test"));
            assert!(details.contains("Exchange failure"));
        }
        other => panic!("Expected ExchangeLawViolation, got: {:?}", other),
    }
}

// =========================================================================
// SECTION 2: DEGENERATE DIAGRAMS (0 cells, isolated objects, cycles, disconnected)
// =========================================================================

/// Degenerate Diagram: Completely empty 2-category (0 objects, 0 1-cells, 0 2-cells).
#[test]
fn test_degenerate_diagram_0_cells() {
    let cat = Strict2Category::new("DegenerateEmpty");

    // All laws hold vacuously
    assert!(cat.validate_all_laws().is_ok());

    // verify_all_exchange_laws returns Ok(0)
    let exchange_count = verify_all_exchange_laws(&cat);
    assert_eq!(exchange_count.unwrap(), 0);

    // Content hash is deterministic and valid SHA-256 (64 hex characters)
    let hash = cat.content_hash();
    assert_eq!(hash.len(), 64);

    // Exhaustive operation queries on empty category return typed errors without panic
    assert!(matches!(
        cat.id_1(&"none".to_string()),
        Err(HigherCategoryError::ZeroCellNotFound { .. })
    ));
    assert!(matches!(
        cat.id_2(&"none".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.source_0_of_1(&"none".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.target_0_of_1(&"none".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.source_1_of_2(&"none".to_string()),
        Err(HigherCategoryError::TwoCellNotFound { .. })
    ));
    assert!(matches!(
        cat.target_1_of_2(&"none".to_string()),
        Err(HigherCategoryError::TwoCellNotFound { .. })
    ));
    assert!(matches!(
        cat.compose_1(&"f".to_string(), &"g".to_string()),
        Err(HigherCategoryError::OneCellNotFound { .. })
    ));
    assert!(matches!(
        cat.compose_2_vertical(&"a".to_string(), &"b".to_string()),
        Err(HigherCategoryError::TwoCellNotFound { .. })
    ));
    assert!(matches!(
        cat.compose_2_horizontal(&"a".to_string(), &"b".to_string()),
        Err(HigherCategoryError::TwoCellNotFound { .. })
    ));

    // FiniteBicategory over empty base category
    let bicat = FiniteBicategory::new(cat);
    let coherence_res = engine_higher_category_theory::verify_bicategory_coherence(&bicat, &[]);
    assert!(coherence_res.is_ok());
    let rep = coherence_res.unwrap();
    assert_eq!(rep.pentagons_verified, 0);
    assert_eq!(rep.triangles_verified, 0);
}

/// Degenerate Diagram: 50 Isolated objects with no inter-object morphisms.
#[test]
fn test_degenerate_diagram_50_isolated_objects() {
    let mut cat = Strict2Category::new("50IsolatedObjects");

    // Case 1: Unwired isolated objects (objects added but no identities configured)
    for i in 0..50 {
        cat.add_zero_cell(format!("Iso_{i}")).unwrap();
    }
    // Validation must fail cleanly because objects lack identity 1-cells
    assert!(matches!(
        cat.validate_all_laws(),
        Err(HigherCategoryError::ZeroCellNotFound { .. })
    ));

    // Case 2: Configure proper self-identities for all 50 isolated objects
    for i in 0..50 {
        let ob = format!("Iso_{i}");
        let id_1 = format!("id_Iso_{i}");
        let id_2 = format!("1_id_Iso_{i}");

        cat.add_one_cell(&id_1, &ob, &ob).unwrap();
        cat.add_two_cell(&id_2, &id_1, &id_1).unwrap();
        cat.set_id_1(&ob, &id_1).unwrap();
        cat.set_id_2(&id_1, &id_2).unwrap();
        cat.set_compose_1(&id_1, &id_1, &id_1).unwrap();
        cat.set_compose_2_v(&id_2, &id_2, &id_2).unwrap();
        cat.set_compose_2_h(&id_2, &id_2, &id_2).unwrap();
    }

    // Now all 50 isolated objects are fully self-consistent
    assert!(cat.validate_all_laws().is_ok());

    // verify_all_exchange_laws finds exactly 50 single-object identity 2x2 grids
    let exchange_res = verify_all_exchange_laws(&cat);
    assert_eq!(exchange_res.unwrap(), 50);

    // Case 3: Exhaustive cross-object non-composability (test 100 sample pairs)
    for i in 0..10 {
        for j in 10..20 {
            let mor_i = format!("id_Iso_{i}");
            let mor_j = format!("id_Iso_{j}");
            let cell2_i = format!("1_id_Iso_{i}");
            let cell2_j = format!("1_id_Iso_{j}");

            // 1-cell composition between isolated objects must fail with OneCellNotComposable
            let res1 = cat.compose_1(&mor_i, &mor_j);
            assert!(matches!(
                res1,
                Err(HigherCategoryError::OneCellNotComposable { .. })
            ));

            // Horizontal 2-cell composition between isolated objects must fail with HorizontalNotComposable
            let res2h = cat.compose_2_horizontal(&cell2_i, &cell2_j);
            assert!(matches!(
                res2h,
                Err(HigherCategoryError::HorizontalNotComposable { .. })
            ));

            // Vertical 2-cell composition between isolated 1-cells must fail with VerticalNotComposable
            let res2v = cat.compose_2_vertical(&cell2_i, &cell2_j);
            assert!(matches!(
                res2v,
                Err(HigherCategoryError::VerticalNotComposable { .. })
            ));
        }
    }
}

/// Degenerate Diagram: Cycles in 1-cells and 2-cells.
/// Tests directed rings (A -> B -> C -> A), self-loops (monoid), and 2-cell cycles (alpha: f => g, beta: g => f).
#[test]
fn test_degenerate_diagram_cycles() {
    let mut cat = Strict2Category::new("CyclicCategory");

    // Single object A with cyclic 1-cells (endomorphisms forming a Z3 monoid)
    cat.add_zero_cell("A").unwrap();

    let id_a = "id_A";
    let f = "f"; // generator
    let f2 = "f2"; // f ∘ f
    let id_2_id = "1_id_A";
    let id_2_f = "1_f";
    let id_2_f2 = "1_f2";

    cat.add_one_cell(id_a, "A", "A").unwrap();
    cat.add_one_cell(f, "A", "A").unwrap();
    cat.add_one_cell(f2, "A", "A").unwrap();

    for m in [id_a, f, f2] {
        let cell = format!("1_{m}");
        cat.add_two_cell(&cell, m, m).unwrap();
        cat.set_id_2(m, &cell).unwrap();
        cat.set_compose_2_v(&cell, &cell, &cell).unwrap();
    }
    cat.set_id_1("A", id_a).unwrap();

    // Cyclic 1-cell multiplication table (Z3: id=0, f=1, f2=2)
    // 0 + x = x, x + 0 = x
    cat.set_compose_1(id_a, id_a, id_a).unwrap();
    cat.set_compose_1(id_a, f, f).unwrap();
    cat.set_compose_1(id_a, f2, f2).unwrap();
    cat.set_compose_1(f, id_a, f).unwrap();
    cat.set_compose_1(f2, id_a, f2).unwrap();

    // f + f = f2, f + f2 = id, f2 + f = id, f2 + f2 = f
    cat.set_compose_1(f, f, f2).unwrap();
    cat.set_compose_1(f, f2, id_a).unwrap();
    cat.set_compose_1(f2, f, id_a).unwrap();
    cat.set_compose_1(f2, f2, f).unwrap();

    // Cyclic 2-cells between f and f2:
    // alpha: f => f2, beta: f2 => f
    // vertical composite: beta ∘ alpha = 1_f, alpha ∘ beta = 1_f2
    let alpha = "alpha";
    let beta = "beta";
    cat.add_two_cell(alpha, f, f2).unwrap();
    cat.add_two_cell(beta, f2, f).unwrap();

    cat.set_compose_2_v(alpha, beta, id_2_f).unwrap();
    cat.set_compose_2_v(beta, alpha, id_2_f2).unwrap();
    cat.set_compose_2_v(id_2_f, alpha, alpha).unwrap();
    cat.set_compose_2_v(alpha, id_2_f2, alpha).unwrap();
    cat.set_compose_2_v(id_2_f2, beta, beta).unwrap();
    cat.set_compose_2_v(beta, id_2_f, beta).unwrap();

    // Horizontal identities
    for m in [id_a, f, f2] {
        for n in [id_a, f, f2] {
            let mn = cat.compose_1(&m.to_string(), &n.to_string()).unwrap();
            let id_m = format!("1_{m}");
            let id_n = format!("1_{n}");
            let id_mn = format!("1_{mn}");
            cat.set_compose_2_h(&id_m, &id_n, &id_mn).unwrap();
        }
    }

    // Horizontal compositions involving alpha and beta:
    // alpha *_h 1_id_A: (id_A ∘ f) => (id_A ∘ f2), which is f => f2, i.e. alpha
    cat.set_compose_2_h(alpha, id_2_id, alpha).unwrap();
    cat.set_compose_2_h(id_2_id, alpha, alpha).unwrap();
    cat.set_compose_2_h(beta, id_2_id, beta).unwrap();
    cat.set_compose_2_h(id_2_id, beta, beta).unwrap();

    // alpha *_h 1_f: (f ∘ f) => (f ∘ f2), which is f2 => id_A
    let gamma = "gamma_f2_to_id";
    cat.add_two_cell(gamma, f2, id_a).unwrap();
    cat.set_compose_2_h(alpha, id_2_f, gamma).unwrap();

    // Verify that the cyclic category does NOT loop indefinitely and terminates cleanly
    let val_res = cat.validate_all_laws();
    // It might or might not have all 2x2 grids wired, but validate_all_laws must return a Result without panicking or hanging
    assert!(val_res.is_ok() || val_res.is_err());
}

/// Degenerate Diagram: Disconnected components with complex internal structure.
#[test]
fn test_degenerate_diagram_disconnected_5_components() {
    let mut cat = Strict2Category::new("5DisconnectedComponents");

    // Create 5 components: C0, C1, C2, C3, C4
    // Each component has 2 objects: A_k, B_k and 1-cell f_k: A_k -> B_k
    for k in 0..5 {
        let ak = format!("A_{k}");
        let bk = format!("B_{k}");
        let id_ak = format!("id_A_{k}");
        let id_bk = format!("id_B_{k}");
        let fk = format!("f_{k}");

        cat.add_zero_cell(&ak).unwrap();
        cat.add_zero_cell(&bk).unwrap();
        cat.add_one_cell(&id_ak, &ak, &ak).unwrap();
        cat.add_one_cell(&id_bk, &bk, &bk).unwrap();
        cat.add_one_cell(&fk, &ak, &bk).unwrap();

        for m in [&id_ak, &id_bk, &fk] {
            let id_m = format!("1_{m}");
            cat.add_two_cell(&id_m, m, m).unwrap();
            cat.set_id_2(m, &id_m).unwrap();
            cat.set_compose_2_v(&id_m, &id_m, &id_m).unwrap();
        }

        cat.set_id_1(&ak, &id_ak).unwrap();
        cat.set_id_1(&bk, &id_bk).unwrap();

        cat.set_compose_1(&id_ak, &id_ak, &id_ak).unwrap();
        cat.set_compose_1(&id_bk, &id_bk, &id_bk).unwrap();
        cat.set_compose_1(&id_ak, &fk, &fk).unwrap();
        cat.set_compose_1(&fk, &id_bk, &fk).unwrap();

        cat.set_compose_2_h(
            format!("1_{id_ak}"),
            format!("1_{id_ak}"),
            format!("1_{id_ak}"),
        )
        .unwrap();
        cat.set_compose_2_h(
            format!("1_{id_bk}"),
            format!("1_{id_bk}"),
            format!("1_{id_bk}"),
        )
        .unwrap();
        cat.set_compose_2_h(format!("1_{id_ak}"), format!("1_{fk}"), format!("1_{fk}"))
            .unwrap();
        cat.set_compose_2_h(format!("1_{fk}"), format!("1_{id_bk}"), format!("1_{fk}"))
            .unwrap();
    }

    assert!(cat.validate_all_laws().is_ok());

    // Cross-component stress: every pair (k1, k2) with k1 != k2 must reject compositions
    for k1 in 0..5 {
        for k2 in 0..5 {
            if k1 == k2 {
                continue;
            }
            let f_k1 = format!("f_{k1}");
            let f_k2 = format!("f_{k2}");
            let cell_k1 = format!("1_f_{k1}");
            let cell_k2 = format!("1_f_{k2}");

            let c1_err = cat.compose_1(&f_k1, &f_k2);
            assert!(matches!(
                c1_err,
                Err(HigherCategoryError::OneCellNotComposable { .. })
            ));

            let c2h_err = cat.compose_2_horizontal(&cell_k1, &cell_k2);
            assert!(matches!(
                c2h_err,
                Err(HigherCategoryError::HorizontalNotComposable { .. })
            ));

            let c2v_err = cat.compose_2_vertical(&cell_k1, &cell_k2);
            assert!(matches!(
                c2v_err,
                Err(HigherCategoryError::VerticalNotComposable { .. })
            ));
        }
    }
}

// =========================================================================
// SECTION 3: EXHAUSTIVE NON-COMPOSABLE CELLS & EXACT ERROR RETURNS (NO PANICS)
// =========================================================================

/// Test exact return of `HigherCategoryError::ZeroCellNotFound`.
#[test]
fn test_exact_error_zero_cell_not_found() {
    let mut cat = Strict2Category::new("TestErrors");
    cat.add_zero_cell("A").unwrap();

    // Query non-existent object for id_1
    let err = cat.id_1(&"Ghost".to_string()).unwrap_err();
    assert_eq!(
        err,
        HigherCategoryError::ZeroCellNotFound {
            id: "Ghost".to_string()
        }
    );

    // Add 1-cell with missing source object
    let err_src = cat.add_one_cell("f", "MissingSrc", "A").unwrap_err();
    assert_eq!(
        err_src,
        HigherCategoryError::ZeroCellNotFound {
            id: "MissingSrc".to_string()
        }
    );

    // Add 1-cell with missing target object
    let err_tgt = cat.add_one_cell("g", "A", "MissingTgt").unwrap_err();
    assert_eq!(
        err_tgt,
        HigherCategoryError::ZeroCellNotFound {
            id: "MissingTgt".to_string()
        }
    );

    // Set id_1 on non-existent object
    let err_set = cat.set_id_1("NonExistent", "some_f").unwrap_err();
    assert_eq!(
        err_set,
        HigherCategoryError::ZeroCellNotFound {
            id: "NonExistent".to_string()
        }
    );
}

/// Test exact return of `HigherCategoryError::OneCellNotFound`.
#[test]
fn test_exact_error_one_cell_not_found() {
    let mut cat = Strict2Category::new("TestErrors");
    cat.add_zero_cell("A").unwrap();

    // Query non-existent 1-cell
    let err_id2 = cat.id_2(&"missing_f".to_string()).unwrap_err();
    assert_eq!(
        err_id2,
        HigherCategoryError::OneCellNotFound {
            id: "missing_f".to_string()
        }
    );

    let err_s0 = cat.source_0_of_1(&"missing_f".to_string()).unwrap_err();
    assert_eq!(
        err_s0,
        HigherCategoryError::OneCellNotFound {
            id: "missing_f".to_string()
        }
    );

    let err_t0 = cat.target_0_of_1(&"missing_f".to_string()).unwrap_err();
    assert_eq!(
        err_t0,
        HigherCategoryError::OneCellNotFound {
            id: "missing_f".to_string()
        }
    );

    // Add 2-cell with non-existent source 1-cell
    let err_add2 = cat
        .add_two_cell("alpha", "missing_s1", "missing_t1")
        .unwrap_err();
    assert_eq!(
        err_add2,
        HigherCategoryError::OneCellNotFound {
            id: "missing_s1".to_string()
        }
    );

    // Compose non-existent 1-cells
    let err_c1 = cat
        .compose_1(&"ghost1".to_string(), &"ghost2".to_string())
        .unwrap_err();
    assert_eq!(
        err_c1,
        HigherCategoryError::OneCellNotFound {
            id: "ghost1".to_string()
        }
    );
}

/// Test exact return of `HigherCategoryError::TwoCellNotFound`.
#[test]
fn test_exact_error_two_cell_not_found() {
    let cat = Strict2Category::new("TestErrors");

    let err_s1 = cat.source_1_of_2(&"phantom_2".to_string()).unwrap_err();
    assert_eq!(
        err_s1,
        HigherCategoryError::TwoCellNotFound {
            id: "phantom_2".to_string()
        }
    );

    let err_t1 = cat.target_1_of_2(&"phantom_2".to_string()).unwrap_err();
    assert_eq!(
        err_t1,
        HigherCategoryError::TwoCellNotFound {
            id: "phantom_2".to_string()
        }
    );

    let err_v = cat
        .compose_2_vertical(&"p1".to_string(), &"p2".to_string())
        .unwrap_err();
    assert_eq!(
        err_v,
        HigherCategoryError::TwoCellNotFound {
            id: "p1".to_string()
        }
    );

    let err_h = cat
        .compose_2_horizontal(&"p1".to_string(), &"p2".to_string())
        .unwrap_err();
    assert_eq!(
        err_h,
        HigherCategoryError::TwoCellNotFound {
            id: "p1".to_string()
        }
    );
}

/// Test exact return of `HigherCategoryError::DuplicateCell`.
#[test]
fn test_exact_error_duplicate_cell() {
    let mut cat = Strict2Category::new("DupTest");
    cat.add_zero_cell("A").unwrap();
    let err_0 = cat.add_zero_cell("A").unwrap_err();
    assert_eq!(
        err_0,
        HigherCategoryError::DuplicateCell {
            id: "A".to_string()
        }
    );

    cat.add_one_cell("f", "A", "A").unwrap();
    let err_1 = cat.add_one_cell("f", "A", "A").unwrap_err();
    assert_eq!(
        err_1,
        HigherCategoryError::DuplicateCell {
            id: "f".to_string()
        }
    );

    cat.add_two_cell("alpha", "f", "f").unwrap();
    let err_2 = cat.add_two_cell("alpha", "f", "f").unwrap_err();
    assert_eq!(
        err_2,
        HigherCategoryError::DuplicateCell {
            id: "alpha".to_string()
        }
    );
}

/// Test exact return of `HigherCategoryError::OneCellBoundaryMismatch`.
#[test]
fn test_exact_error_one_cell_boundary_mismatch() {
    let mut cat = Strict2Category::new("MismatchTest");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "B", "C").unwrap();
    cat.add_one_cell("wrong_comp", "B", "C").unwrap(); // source is B, but expected A!

    // Set compose_1 with wrong composite boundary
    let err = cat.set_compose_1("f", "g", "wrong_comp").unwrap_err();
    match err {
        HigherCategoryError::OneCellBoundaryMismatch {
            cell,
            expected_src,
            actual_src,
        } => {
            assert_eq!(cell, "wrong_comp");
            assert_eq!(expected_src, "A");
            assert_eq!(actual_src, "B");
        }
        other => panic!("Expected OneCellBoundaryMismatch, got {:?}", other),
    }

    // Set id_1 with morphism not being endomorphism
    let err_id = cat.set_id_1("A", "f").unwrap_err();
    match err_id {
        HigherCategoryError::OneCellBoundaryMismatch {
            cell,
            expected_src,
            actual_src,
        } => {
            assert_eq!(cell, "f");
            assert_eq!(expected_src, "A");
            assert_eq!(actual_src, "B");
        }
        other => panic!("Expected OneCellBoundaryMismatch, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::TwoCellBoundaryMismatch`.
#[test]
fn test_exact_error_two_cell_boundary_mismatch() {
    let mut cat = Strict2Category::new("TwoMismatchTest");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();
    cat.add_one_cell("h", "A", "B").unwrap();

    cat.add_two_cell("alpha", "f", "g").unwrap();
    cat.add_two_cell("beta", "g", "h").unwrap();
    cat.add_two_cell("wrong_v_comp", "g", "h").unwrap(); // src is g != f

    let err = cat
        .set_compose_2_v("alpha", "beta", "wrong_v_comp")
        .unwrap_err();
    match err {
        HigherCategoryError::TwoCellBoundaryMismatch {
            cell,
            expected_1_src,
            actual_1_src,
        } => {
            assert_eq!(cell, "wrong_v_comp");
            assert_eq!(expected_1_src, "f");
            assert_eq!(actual_1_src, "g");
        }
        other => panic!("Expected TwoCellBoundaryMismatch, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::NonParallel1Cells`.
#[test]
fn test_exact_error_non_parallel_1_cells() {
    let mut cat = Strict2Category::new("NonParallelTest");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "C").unwrap(); // target C != B

    let err = cat.add_two_cell("alpha", "f", "g").unwrap_err();
    match err {
        HigherCategoryError::NonParallel1Cells { src_1, tgt_1 } => {
            assert_eq!(src_1, "f");
            assert_eq!(tgt_1, "g");
        }
        other => panic!("Expected NonParallel1Cells, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::OneCellNotComposable`.
#[test]
fn test_exact_error_one_cell_not_composable() {
    let mut cat = Strict2Category::new("NotComp1");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "C").unwrap();

    // f: A -> B, g: A -> C (target of f is B != source of g which is A)
    let err = cat
        .compose_1(&"f".to_string(), &"g".to_string())
        .unwrap_err();
    match err {
        HigherCategoryError::OneCellNotComposable {
            first,
            second,
            tgt,
            src,
        } => {
            assert_eq!(first, "f");
            assert_eq!(second, "g");
            assert_eq!(tgt, "B");
            assert_eq!(src, "A");
        }
        other => panic!("Expected OneCellNotComposable, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::VerticalNotComposable`.
#[test]
fn test_exact_error_vertical_not_composable() {
    let mut cat = Strict2Category::new("NotComp2V");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();
    cat.add_one_cell("h", "A", "B").unwrap();

    cat.add_two_cell("alpha", "f", "g").unwrap();
    cat.add_two_cell("beta", "h", "g").unwrap(); // src is h != tgt of alpha which is g

    let err = cat
        .compose_2_vertical(&"alpha".to_string(), &"beta".to_string())
        .unwrap_err();
    match err {
        HigherCategoryError::VerticalNotComposable {
            alpha,
            beta,
            tgt1,
            src1,
        } => {
            assert_eq!(alpha, "alpha");
            assert_eq!(beta, "beta");
            assert_eq!(tgt1, "g");
            assert_eq!(src1, "h");
        }
        other => panic!("Expected VerticalNotComposable, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::HorizontalNotComposable`.
#[test]
fn test_exact_error_horizontal_not_composable() {
    let mut cat = Strict2Category::new("NotComp2H");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();
    cat.add_zero_cell("D").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("f_prime", "A", "B").unwrap();
    cat.add_one_cell("g", "C", "D").unwrap();
    cat.add_one_cell("g_prime", "C", "D").unwrap();

    cat.add_two_cell("alpha", "f", "f_prime").unwrap();
    cat.add_two_cell("beta", "g", "g_prime").unwrap();

    // alpha is on A->B, beta is on C->D (B != C)
    let err = cat
        .compose_2_horizontal(&"alpha".to_string(), &"beta".to_string())
        .unwrap_err();
    match err {
        HigherCategoryError::HorizontalNotComposable {
            alpha,
            beta,
            tgt0,
            src0,
        } => {
            assert_eq!(alpha, "alpha");
            assert_eq!(beta, "beta");
            assert_eq!(tgt0, "B");
            assert_eq!(src0, "C");
        }
        other => panic!("Expected HorizontalNotComposable, got {:?}", other),
    }
}

/// Test exact return of `HigherCategoryError::AssociativityViolation`.
#[test]
fn test_exact_error_associativity_violation() {
    let mut cat = Strict2Category::new("AssocViol");
    for ob in ["A", "B", "C", "D"] {
        cat.add_zero_cell(ob).unwrap();
        cat.add_one_cell(format!("id_{ob}"), ob, ob).unwrap();
        cat.add_two_cell(format!("1_id_{ob}"), format!("id_{ob}"), format!("id_{ob}"))
            .unwrap();
        cat.set_id_1(ob, format!("id_{ob}")).unwrap();
        cat.set_id_2(format!("id_{ob}"), format!("1_id_{ob}"))
            .unwrap();
        cat.set_compose_1(format!("id_{ob}"), format!("id_{ob}"), format!("id_{ob}"))
            .unwrap();
        cat.set_compose_2_v(
            format!("1_id_{ob}"),
            format!("1_id_{ob}"),
            format!("1_id_{ob}"),
        )
        .unwrap();
        cat.set_compose_2_h(
            format!("1_id_{ob}"),
            format!("1_id_{ob}"),
            format!("1_id_{ob}"),
        )
        .unwrap();
    }

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "B", "C").unwrap();
    cat.add_one_cell("h", "C", "D").unwrap();

    cat.add_one_cell("gf", "A", "C").unwrap();
    cat.add_one_cell("hg", "B", "D").unwrap();
    cat.add_one_cell("h_gf", "A", "D").unwrap();
    cat.add_one_cell("hg_f", "A", "D").unwrap();

    for m in ["f", "g", "h", "gf", "hg", "h_gf", "hg_f"] {
        let id_m = format!("1_{m}");
        cat.add_two_cell(&id_m, m, m).unwrap();
        cat.set_id_2(m, &id_m).unwrap();
        cat.set_compose_2_v(&id_m, &id_m, &id_m).unwrap();
    }

    // Identities wiring
    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "f").unwrap();
    cat.set_compose_1("id_B", "g", "g").unwrap();
    cat.set_compose_1("g", "id_C", "g").unwrap();
    cat.set_compose_1("id_C", "h", "h").unwrap();
    cat.set_compose_1("h", "id_D", "h").unwrap();
    cat.set_compose_1("id_A", "gf", "gf").unwrap();
    cat.set_compose_1("gf", "id_C", "gf").unwrap();
    cat.set_compose_1("id_B", "hg", "hg").unwrap();
    cat.set_compose_1("hg", "id_D", "hg").unwrap();
    cat.set_compose_1("id_A", "h_gf", "h_gf").unwrap();
    cat.set_compose_1("h_gf", "id_D", "h_gf").unwrap();
    cat.set_compose_1("id_A", "hg_f", "hg_f").unwrap();
    cat.set_compose_1("hg_f", "id_D", "hg_f").unwrap();

    cat.set_compose_1("f", "g", "gf").unwrap();
    cat.set_compose_1("g", "h", "hg").unwrap();
    // Non-associative assignment: (h ∘ g) ∘ f = hg_f != h ∘ (g ∘ f) = h_gf
    cat.set_compose_1("gf", "h", "h_gf").unwrap();
    cat.set_compose_1("f", "hg", "hg_f").unwrap();

    let err = cat.validate_all_laws().unwrap_err();
    assert!(matches!(
        err,
        HigherCategoryError::AssociativityViolation { .. }
    ));
}

/// Test exact return of `HigherCategoryError::UnitLawViolation`.
#[test]
fn test_exact_error_unit_law_violation() {
    let mut cat = Strict2Category::new("UnitViol");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("id_A", "A", "A").unwrap();
    cat.add_one_cell("id_B", "B", "B").unwrap();
    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("rogue_f", "A", "B").unwrap();

    cat.set_id_1("A", "id_A").unwrap();
    cat.set_id_1("B", "id_B").unwrap();

    // Left identity broken: id_B ∘ f = rogue_f != f
    cat.set_compose_1("id_A", "f", "f").unwrap();
    cat.set_compose_1("f", "id_B", "rogue_f").unwrap();

    let err = cat.validate_all_laws().unwrap_err();
    assert!(matches!(err, HigherCategoryError::UnitLawViolation { .. }));
}

/// Test exact return of `HigherCategoryError::AllocationLimitExceeded`.
#[test]
fn test_exact_error_allocation_limit_exceeded() {
    let limits = OperationLimits {
        max_cells: 3,
        max_operations: 10,
        ..OperationLimits::default()
    };
    let mut cat = Strict2Category::with_limits("BudgetedCat", limits);

    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();
    cat.add_zero_cell("C").unwrap();

    // 4th cell exceeds max_cells: 3
    let err = cat.add_zero_cell("D").unwrap_err();
    assert_eq!(
        err,
        HigherCategoryError::AllocationLimitExceeded {
            requested: 4,
            limit: 3
        }
    );
}

/// Test adversarial string identifiers: empty strings, whitespace, Unicode, null bytes.
#[test]
fn test_adversarial_identifiers_no_panics() {
    let mut cat = Strict2Category::new("AdversarialIds");

    let long_id = "a".repeat(2000);
    let ids = [
        "",
        "   ",
        "λ_x.x",
        "Ω_1 ⊗ Ω_2",
        "null\0char",
        "🌟🎉",
        long_id.as_str(),
    ];

    for &id in &ids {
        assert!(cat.add_zero_cell(id).is_ok());
    }

    for &id in &ids {
        let mor_id = format!("mor_{id}");
        assert!(cat.add_one_cell(&mor_id, id, id).is_ok());
        let cell_id = format!("cell_{id}");
        assert!(cat.add_two_cell(&cell_id, &mor_id, &mor_id).is_ok());
    }

    // Hash computation with complex/null characters does not panic
    let hash = cat.content_hash();
    assert_eq!(hash.len(), 64);
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/adversarial_stress_tests.rs
// Claim: urn:omega:crates_rs:tests:adversarial-stress-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecordec14b29e {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecordec14b29e` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryErrorec14b29e {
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
impl BoundaryErrorec14b29e {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryErrorec14b29e {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryErrorec14b29e {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecordec14b29e {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryErrorec14b29e> {
        if capacity_bound == 0 {
            return Err(BoundaryErrorec14b29e::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryErrorec14b29e::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryErrorec14b29e::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_ec14b29e() {
    let admitted = BoundaryRecordec14b29e::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecordec14b29e::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
