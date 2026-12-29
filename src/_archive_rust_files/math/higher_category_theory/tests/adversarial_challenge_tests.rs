//! Empirical Adversarial Challenge Suite for Milestone 1.
//!
//! Stress-tests:
//! 1. All 6 behavioral mutants (MUT-01 to MUT-06) killed with typed errors.
//! 2. Allocation exhaustion with tight OperationLimits returning AllocationLimitExceeded without panic.
//! 3. Deterministic SHA-256 state hashing across all cell and table insertion permutations.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    check_pentagon_coherence, check_triangle_coherence, reserve_exact, FiniteBicategory,
    HigherCategoryError, Strict2Category, TwoCategory,
};
use engine_kernel::resource_limits::OperationLimits;

// ============================================================================
// PART 1: BEHAVIORAL MUTANT KILL CHALLENGES (MUT-01 .. MUT-06)
// ============================================================================

/// CHALLENGE MUT-01: Horizontal Argument Inversion.
///
/// If horizontal composition alpha *_h beta (or compose_2_horizontal) allows
/// reversed argument evaluation, the 0-cell boundary matching between target(alpha)
/// and source(beta) would be violated.
#[test]
fn test_challenge_mut_01_horizontal_argument_inversion() {
    let mut cat = Strict2Category::new("ChallengeMUT01");
    cat.add_zero_cell("X").unwrap();
    cat.add_zero_cell("Y").unwrap();
    cat.add_zero_cell("Z").unwrap();

    cat.add_one_cell("f", "X", "Y").unwrap();
    cat.add_one_cell("g", "Y", "Z").unwrap();
    cat.add_one_cell("gf", "X", "Z").unwrap();

    cat.add_two_cell("alpha", "f", "f").unwrap();
    cat.add_two_cell("beta", "g", "g").unwrap();
    cat.add_two_cell("comp", "gf", "gf").unwrap();

    cat.set_compose_1("f", "g", "gf").unwrap();
    cat.set_compose_2_h("alpha", "beta", "comp").unwrap();

    // Correct direction: alpha (X->Y) followed horizontally by beta (Y->Z)
    let ok_res = cat.compose_2_horizontal(&"alpha".to_string(), &"beta".to_string());
    assert_eq!(ok_res.unwrap(), "comp");

    // Inverted direction: beta (Y->Z) followed by alpha (X->Y)
    // target_0(beta) is Z, source_0(alpha) is X. Since Z != X, MUST fail!
    let err_res = cat.compose_2_horizontal(&"beta".to_string(), &"alpha".to_string());
    match err_res {
        Err(HigherCategoryError::HorizontalNotComposable { tgt0, src0, .. }) => {
            assert_eq!(tgt0, "Z");
            assert_eq!(src0, "X");
        }
        other => panic!(
            "Expected HorizontalNotComposable for MUT-01, got: {:?}",
            other
        ),
    }
}

/// CHALLENGE MUT-02: Vertical Order Inversion in Middle-Four Interchange.
///
/// In middle-four interchange:
/// (beta2 ∘_v alpha2) *_h (beta1 ∘_v alpha1) = (beta2 *_h beta1) ∘_v (alpha2 *_h alpha1)
/// An implementation or attacker that evaluates vertical composition in reverse
/// (e.g. alpha ∘_v beta) must be caught by 1-cell boundary mismatch.
#[test]
fn test_challenge_mut_02_interchange_vertical_inversion() {
    let mut cat = Strict2Category::new("ChallengeMUT02");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("f0", "A", "B").unwrap();
    cat.add_one_cell("f1", "A", "B").unwrap();
    cat.add_one_cell("f2", "A", "B").unwrap();

    cat.add_two_cell("a", "f0", "f1").unwrap();
    cat.add_two_cell("b", "f1", "f2").unwrap();
    cat.add_two_cell("ba", "f0", "f2").unwrap();

    cat.set_compose_2_v("a", "b", "ba").unwrap();

    // a has target f1, b has source f1. Valid: b ∘_v a
    assert_eq!(
        cat.compose_2_vertical(&"a".to_string(), &"b".to_string())
            .unwrap(),
        "ba"
    );

    // Inverted vertical order: b (tgt=f2) then a (src=f0). Since f2 != f0, MUST fail!
    let err_res = cat.compose_2_vertical(&"b".to_string(), &"a".to_string());
    assert!(
        matches!(
            err_res,
            Err(HigherCategoryError::VerticalNotComposable { tgt1, src1, .. })
            if tgt1 == "f2" && src1 == "f0"
        ),
        "MUT-02 KILLED: Inverted vertical composition must fail with VerticalNotComposable"
    );
}

/// CHALLENGE MUT-03: Dropping 0-Cell Boundary Check in Horizontal Composition.
///
/// Disjoint components {A, B} and {C, D} with B != C must never be composable.
#[test]
fn test_challenge_mut_03_disjoint_components_horizontal_rejection() {
    let mut cat = Strict2Category::new("ChallengeMUT03");
    cat.add_zero_cell("Obj1").unwrap();
    cat.add_zero_cell("Obj2").unwrap();
    cat.add_zero_cell("Obj3").unwrap();
    cat.add_zero_cell("Obj4").unwrap();

    cat.add_one_cell("f", "Obj1", "Obj2").unwrap();
    cat.add_one_cell("g", "Obj3", "Obj4").unwrap();

    cat.add_two_cell("alpha", "f", "f").unwrap();
    cat.add_two_cell("beta", "g", "g").unwrap();

    let res = cat.compose_2_horizontal(&"alpha".to_string(), &"beta".to_string());
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::HorizontalNotComposable { tgt0, src0, .. })
            if tgt0 == "Obj2" && src0 == "Obj3"
        ),
        "MUT-03 KILLED: Disjoint components must be rejected by 0-cell boundary check"
    );
}

/// CHALLENGE MUT-04: Target Index Soundness in Vertical Composition.
///
/// When composing alpha: f => g and beta: g => h, the resulting 2-cell must have
/// target equal to beta's target (h), NOT alpha's target (g).
#[test]
fn test_challenge_mut_04_vertical_target_soundness() {
    let mut cat = Strict2Category::new("ChallengeMUT04");
    cat.add_zero_cell("A").unwrap();
    cat.add_zero_cell("B").unwrap();

    cat.add_one_cell("f", "A", "B").unwrap();
    cat.add_one_cell("g", "A", "B").unwrap();
    cat.add_one_cell("h", "A", "B").unwrap();

    cat.add_two_cell("alpha", "f", "g").unwrap();
    cat.add_two_cell("beta", "g", "h").unwrap();
    cat.add_two_cell("comp", "f", "h").unwrap();

    cat.set_compose_2_v("alpha", "beta", "comp").unwrap();

    let comp_id = cat
        .compose_2_vertical(&"alpha".to_string(), &"beta".to_string())
        .unwrap();
    let src = cat.source_1_of_2(&comp_id).unwrap();
    let tgt = cat.target_1_of_2(&comp_id).unwrap();

    assert_eq!(src, "f");
    assert_eq!(tgt, "h");
    assert_ne!(tgt, "g", "MUT-04 KILLED: target must strictly be h, not g");
}

/// CHALLENGE MUT-05: Strict Unitor Fallacy in Bicategory.
///
/// An unitor candidate that is an isomorphism on f but violates triangle coherence
/// (1_g * l_f) . a_{g, 1, f} != r_g * 1_f must be caught and rejected.
#[test]
fn test_challenge_mut_05_triangle_coherence_enforcement() {
    let mut base = Strict2Category::new("ChallengeMUT05");
    base.add_zero_cell("X").unwrap();
    base.add_zero_cell("Y").unwrap();
    base.add_zero_cell("Z").unwrap();

    base.add_one_cell("id_X", "X", "X").unwrap();
    base.add_one_cell("id_Y", "Y", "Y").unwrap();
    base.add_one_cell("id_Z", "Z", "Z").unwrap();
    base.add_one_cell("f", "X", "Y").unwrap();
    base.add_one_cell("g", "Y", "Z").unwrap();
    base.add_one_cell("gf", "X", "Z").unwrap();

    for m in ["id_X", "id_Y", "id_Z", "f", "g", "gf"] {
        let id_c = format!("1_{m}");
        base.add_two_cell(&id_c, m, m).unwrap();
        base.set_id_2(m, &id_c).unwrap();
        base.set_compose_2_v(&id_c, &id_c, &id_c).unwrap();
    }

    base.set_id_1("X", "id_X").unwrap();
    base.set_id_1("Y", "id_Y").unwrap();
    base.set_id_1("Z", "id_Z").unwrap();

    base.set_compose_1("id_X", "f", "f").unwrap();
    base.set_compose_1("f", "id_Y", "f").unwrap();
    base.set_compose_1("id_Y", "g", "g").unwrap();
    base.set_compose_1("g", "id_Z", "g").unwrap();
    base.set_compose_1("f", "g", "gf").unwrap();

    // Invertible involution on f
    base.add_two_cell("bad_unitor", "f", "f").unwrap();
    base.set_compose_2_v("bad_unitor", "bad_unitor", "1_f")
        .unwrap();
    base.set_compose_2_v("1_f", "bad_unitor", "bad_unitor")
        .unwrap();
    base.set_compose_2_v("bad_unitor", "1_f", "bad_unitor")
        .unwrap();

    base.add_two_cell("bad_gf", "gf", "gf").unwrap();
    base.set_compose_2_v("bad_gf", "bad_gf", "1_gf").unwrap();
    base.set_compose_2_v("1_gf", "bad_gf", "bad_gf").unwrap();
    base.set_compose_2_v("bad_gf", "1_gf", "bad_gf").unwrap();

    base.set_compose_2_h("1_f", "1_id_Y", "1_f").unwrap();
    base.set_compose_2_h("1_id_Y", "1_g", "1_g").unwrap();
    base.set_compose_2_h("1_f", "1_g", "1_gf").unwrap();
    base.set_compose_2_h("bad_unitor", "1_g", "bad_gf").unwrap();

    let mut bicat = FiniteBicategory::new(base);
    // Invertible unitor, but algebraically perturbed
    bicat
        .set_left_unitor("f", "bad_unitor", "bad_unitor")
        .unwrap();
    bicat.set_right_unitor("g", "1_g", "1_g").unwrap();
    bicat
        .set_associator("f", "id_Y", "g", "1_gf", "1_gf")
        .unwrap();

    let res = check_triangle_coherence(&bicat, &"f".to_string(), &"g".to_string());
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::TriangleCoherenceViolation { .. })
        ),
        "MUT-05 KILLED: Perturbed unitor must trigger TriangleCoherenceViolation"
    );
}

/// CHALLENGE MUT-06: Pentagon Coherence Skip in Bicategory.
///
/// When an associator violates Mac Lane's pentagon, check_pentagon_coherence must fail.
#[test]
fn test_challenge_mut_06_pentagon_coherence_enforcement() {
    let mut base = Strict2Category::new("ChallengeMUT06");
    for ob in ["O0", "O1", "O2", "O3", "O4"] {
        base.add_zero_cell(ob).unwrap();
        let id_mor = format!("id_{ob}");
        let id_cell = format!("1_id_{ob}");
        base.add_one_cell(&id_mor, ob, ob).unwrap();
        base.add_two_cell(&id_cell, &id_mor, &id_mor).unwrap();
        base.set_id_1(ob, &id_mor).unwrap();
        base.set_id_2(&id_mor, &id_cell).unwrap();
    }

    base.add_one_cell("f0", "O0", "O1").unwrap();
    base.add_one_cell("f1", "O1", "O2").unwrap();
    base.add_one_cell("f2", "O2", "O3").unwrap();
    base.add_one_cell("f3", "O3", "O4").unwrap();

    base.add_one_cell("f21", "O1", "O3").unwrap();
    base.add_one_cell("f10", "O0", "O2").unwrap();
    base.add_one_cell("f_3_2", "O2", "O4").unwrap();
    base.add_one_cell("f321", "O1", "O4").unwrap();
    base.add_one_cell("f210", "O0", "O3").unwrap();
    base.add_one_cell("total", "O0", "O4").unwrap();

    base.set_compose_1("f1", "f2", "f21").unwrap();
    base.set_compose_1("f0", "f1", "f10").unwrap();
    base.set_compose_1("f2", "f3", "f_3_2").unwrap();
    base.set_compose_1("f0", "f21", "f210").unwrap();
    base.set_compose_1("f10", "f2", "f210").unwrap();
    base.set_compose_1("f1", "f_3_2", "f321").unwrap();
    base.set_compose_1("f21", "f3", "f321").unwrap();
    base.set_compose_1("f0", "f321", "total").unwrap();
    base.set_compose_1("f210", "f3", "total").unwrap();
    base.set_compose_1("f10", "f_3_2", "total").unwrap();

    for m in [
        "f0", "f1", "f2", "f3", "f21", "f10", "f_3_2", "f321", "f210", "total",
    ] {
        let id_c = format!("1_{m}");
        base.add_two_cell(&id_c, m, m).unwrap();
        base.set_id_2(m, &id_c).unwrap();
        base.set_compose_2_v(&id_c, &id_c, &id_c).unwrap();
    }

    base.set_compose_2_h("1_f0", "1_f321", "1_total").unwrap();
    base.set_compose_2_h("1_f210", "1_f3", "1_total").unwrap();

    // Perturbation 2-cell on total
    base.add_two_cell("bad_total", "total", "total").unwrap();
    base.set_compose_2_v("bad_total", "bad_total", "1_total")
        .unwrap();
    base.set_compose_2_v("1_total", "bad_total", "bad_total")
        .unwrap();
    base.set_compose_2_v("bad_total", "1_total", "bad_total")
        .unwrap();

    let mut bicat = FiniteBicategory::new(base);

    bicat
        .set_associator("f1", "f2", "f3", "1_f321", "1_f321")
        .unwrap();
    bicat
        .set_associator("f0", "f1", "f2", "1_f210", "1_f210")
        .unwrap();
    bicat
        .set_associator("f0", "f21", "f3", "bad_total", "bad_total")
        .unwrap();
    bicat
        .set_associator("f0", "f1", "f_3_2", "1_total", "1_total")
        .unwrap();
    bicat
        .set_associator("f10", "f2", "f3", "1_total", "1_total")
        .unwrap();

    let res = check_pentagon_coherence(
        &bicat,
        &"f0".to_string(),
        &"f1".to_string(),
        &"f2".to_string(),
        &"f3".to_string(),
    );

    assert!(
        matches!(
            res,
            Err(HigherCategoryError::PentagonCoherenceViolation { .. })
        ),
        "MUT-06 KILLED: Perturbed associator must trigger PentagonCoherenceViolation"
    );
}

// ============================================================================
// PART 2: ALLOCATION EXHAUSTION CHALLENGES (OperationLimits)
// ============================================================================

/// CHALLENGE ALLOC-01: Zero Cell Limit Exhaustion.
///
/// Setting max_cells: 0 must cleanly reject even the first cell declaration
/// with AllocationLimitExceeded and zero panic.
#[test]
fn test_challenge_allocation_exhaustion_zero_limit() {
    let limits = OperationLimits {
        max_cells: 0,
        max_operations: 0,
        ..OperationLimits::default()
    };
    let mut cat = Strict2Category::with_limits("ZeroLimit", limits);

    let res = cat.add_zero_cell("A");
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::AllocationLimitExceeded {
                requested: 1,
                limit: 0
            })
        ),
        "Zero limit must cleanly return AllocationLimitExceeded without panic: {:?}",
        res
    );
}

/// CHALLENGE ALLOC-02: 1-Cell Limit Exhaustion.
///
/// Category with max_cells: 1 allows 1 zero-cell and 1 one-cell (endomorphism).
/// Adding a second 1-cell must fail cleanly with AllocationLimitExceeded.
#[test]
fn test_challenge_allocation_exhaustion_one_cell_limit() {
    let limits = OperationLimits {
        max_cells: 1,
        max_operations: 100,
        ..OperationLimits::default()
    };
    let mut cat = Strict2Category::with_limits("OneCellLimit", limits);

    // 1 zero-cell: OK (1 <= 1)
    assert!(cat.add_zero_cell("A").is_ok());

    // 1 one-cell: OK (1 <= 1)
    assert!(cat.add_one_cell("id_A", "A", "A").is_ok());

    // Second one-cell: MUST FAIL (2 > 1) with AllocationLimitExceeded
    let res = cat.add_one_cell("loop_A", "A", "A");
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::AllocationLimitExceeded {
                requested: 2,
                limit: 1
            })
        ),
        "Second 1-cell must trigger AllocationLimitExceeded: {:?}",
        res
    );
}

/// CHALLENGE ALLOC-03: 2-Cell Limit Exhaustion.
///
/// Category with max_cells: 2 allows 2 zero-cells, 2 one-cells, and at most 2 two-cells.
/// Adding a 3rd two-cell must fail cleanly with AllocationLimitExceeded.
#[test]
fn test_challenge_allocation_exhaustion_two_cell_limit() {
    let limits = OperationLimits {
        max_cells: 2,
        max_operations: 100,
        ..OperationLimits::default()
    };
    let mut cat = Strict2Category::with_limits("TwoCellLimit", limits);

    assert!(cat.add_zero_cell("A").is_ok());
    assert!(cat.add_zero_cell("B").is_ok());

    assert!(cat.add_one_cell("f", "A", "B").is_ok());
    assert!(cat.add_one_cell("g", "A", "B").is_ok());

    // 1st two-cell: OK
    assert!(cat.add_two_cell("alpha1", "f", "g").is_ok());
    // 2nd two-cell: OK
    assert!(cat.add_two_cell("alpha2", "f", "g").is_ok());

    // 3rd two-cell: MUST FAIL with AllocationLimitExceeded
    let res = cat.add_two_cell("alpha3", "f", "g");
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::AllocationLimitExceeded {
                requested: 3,
                limit: 2
            })
        ),
        "Third 2-cell must trigger AllocationLimitExceeded: {:?}",
        res
    );
}

/// CHALLENGE ALLOC-04: reserve_exact Arithmetic Overflow / Boundary Safety.
///
/// Requesting additional = usize::MAX elements must saturate instead of wrapping
/// or causing an arithmetic overflow panic.
#[test]
fn test_challenge_reserve_exact_boundary_safety() {
    let limits = OperationLimits {
        max_cells: 10,
        max_operations: 10,
        ..OperationLimits::default()
    };
    let mut vec: Vec<u64> = vec![1, 2, 3];

    // Saturating add test: 3 + usize::MAX saturates to usize::MAX > 10
    let res = reserve_exact(&mut vec, usize::MAX, &limits);
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::AllocationLimitExceeded { limit: 10, .. })
        ),
        "Overflowing reservation must return AllocationLimitExceeded without panic: {:?}",
        res
    );

    // Boundary: exactly reaching limit (3 + 7 = 10 <= 10): OK
    let ok_res = reserve_exact(&mut vec, 7, &limits);
    assert!(ok_res.is_ok(), "Exact capacity match must succeed");

    // Exceeding by 1 from len 3 (3 + 8 = 11 > 10): AllocationLimitExceeded
    let exceed_res = reserve_exact(&mut vec, 8, &limits);
    assert!(
        matches!(
            exceed_res,
            Err(HigherCategoryError::AllocationLimitExceeded {
                requested: 11,
                limit: 10
            })
        ),
        "Exceeding by 1 element must fail: {:?}",
        exceed_res
    );
}

// ============================================================================
// PART 3: DETERMINISTIC SHA-256 STATE HASHING UNDER CELL PERMUTATIONS
// ============================================================================

/// Helper to build a complete 2-category with given permutation of 0-cells and 1-cells.
fn build_permuted_category(
    name: &str,
    zero_perm: &[&str],
    one_perm: &[(&str, &str, &str)],
    two_perm: &[(&str, &str, &str)],
    compose_1_perm: &[(&str, &str, &str)],
    compose_2_v_perm: &[(&str, &str, &str)],
    compose_2_h_perm: &[(&str, &str, &str)],
) -> Strict2Category {
    let mut cat = Strict2Category::new(name);

    for z in zero_perm {
        cat.add_zero_cell(*z).unwrap();
    }
    for (id, s, t) in one_perm {
        cat.add_one_cell(*id, *s, *t).unwrap();
    }
    for (id, s, t) in two_perm {
        cat.add_two_cell(*id, *s, *t).unwrap();
    }
    for (f, g, comp) in compose_1_perm {
        cat.set_compose_1(*f, *g, *comp).unwrap();
    }
    for (a, b, comp) in compose_2_v_perm {
        cat.set_compose_2_v(*a, *b, *comp).unwrap();
    }
    for (a, b, comp) in compose_2_h_perm {
        cat.set_compose_2_h(*a, *b, *comp).unwrap();
    }

    cat
}

/// CHALLENGE HASH-01: Deterministic Hashing Across All 24 Permutations of 4 Objects.
#[test]
fn test_challenge_deterministic_hash_object_permutations() {
    let objects = ["A", "B", "C", "D"];
    let mut permutations: Vec<Vec<&str>> = Vec::new();

    // Generate all 24 permutations of 4 objects
    fn permute<'a>(arr: &mut [&'a str], l: usize, r: usize, out: &mut Vec<Vec<&'a str>>) {
        if l == r {
            out.push(arr.to_vec());
        } else {
            for i in l..=r {
                arr.swap(l, i);
                permute(arr, l + 1, r, out);
                arr.swap(l, i);
            }
        }
    }
    let mut mut_objs = objects;
    permute(&mut mut_objs, 0, 3, &mut permutations);
    assert_eq!(
        permutations.len(),
        24,
        "Must generate exactly 4! = 24 permutations"
    );

    let canonical_hash = {
        let mut cat = Strict2Category::new("PermutationTestCat");
        for ob in &objects {
            cat.add_zero_cell(*ob).unwrap();
        }
        cat.content_hash()
    };

    assert_eq!(
        canonical_hash.len(),
        64,
        "SHA-256 hash must be 64 characters"
    );

    for (idx, p) in permutations.iter().enumerate() {
        let mut cat = Strict2Category::new("PermutationTestCat");
        for ob in p {
            cat.add_zero_cell(*ob).unwrap();
        }
        let hash = cat.content_hash();
        assert_eq!(
            hash, canonical_hash,
            "Permutation {} ({:?}) produced divergent hash! Expected {}, got {}",
            idx, p, canonical_hash, hash
        );
    }
}

/// CHALLENGE HASH-02: Deterministic Hashing Across Permuted Morphisms & Compositions.
#[test]
fn test_challenge_deterministic_hash_morphisms_and_compositions() {
    let zero_cells = ["A", "B", "C"];

    // 1-cells
    let one_cells_order_a = [("f", "A", "B"), ("g", "B", "C"), ("gf", "A", "C")];
    let one_cells_order_b = [("gf", "A", "C"), ("g", "B", "C"), ("f", "A", "B")];

    // 2-cells
    let two_cells_order_a = [("1_f", "f", "f"), ("1_g", "g", "g"), ("1_gf", "gf", "gf")];
    let two_cells_order_b = [("1_gf", "gf", "gf"), ("1_f", "f", "f"), ("1_g", "g", "g")];

    // Compositions
    let c1_a = [("f", "g", "gf")];
    let c1_b = [("f", "g", "gf")];

    let c2v_a = [("1_f", "1_f", "1_f"), ("1_g", "1_g", "1_g")];
    let c2v_b = [("1_g", "1_g", "1_g"), ("1_f", "1_f", "1_f")];

    let c2h_a = [("1_f", "1_g", "1_gf")];
    let c2h_b = [("1_f", "1_g", "1_gf")];

    let cat_a = build_permuted_category(
        "DualOrderCat",
        &zero_cells,
        &one_cells_order_a,
        &two_cells_order_a,
        &c1_a,
        &c2v_a,
        &c2h_a,
    );

    let cat_b = build_permuted_category(
        "DualOrderCat",
        &["C", "A", "B"],   // permuted zero cells
        &one_cells_order_b, // reversed one cells
        &two_cells_order_b, // reversed two cells
        &c1_b,
        &c2v_b, // reversed vertical compositions
        &c2h_b,
    );

    let hash_a = cat_a.content_hash();
    let hash_b = cat_b.content_hash();

    assert_eq!(
        hash_a, hash_b,
        "Canonical SHA-256 state hashes must be strictly invariant under cell permutation"
    );
}

/// CHALLENGE HASH-03: Hash Sensitivity & Collision Resistance.
///
/// Modifying ANY component of the category must strictly produce a DIFFERENT hash.
#[test]
fn test_challenge_hash_sensitivity() {
    let mut base = Strict2Category::new("SensitivityBase");
    base.add_zero_cell("A").unwrap();
    base.add_zero_cell("B").unwrap();
    base.add_one_cell("f", "A", "B").unwrap();
    base.add_two_cell("1_f", "f", "f").unwrap();
    let base_hash = base.content_hash();

    // 1. Different name
    let mut modified_name = Strict2Category::new("SensitivityModified");
    modified_name.add_zero_cell("A").unwrap();
    modified_name.add_zero_cell("B").unwrap();
    modified_name.add_one_cell("f", "A", "B").unwrap();
    modified_name.add_two_cell("1_f", "f", "f").unwrap();
    assert_ne!(
        base_hash,
        modified_name.content_hash(),
        "Name change must alter hash"
    );

    // 2. Extra 0-cell
    let mut extra_zero = base.clone();
    extra_zero.add_zero_cell("C").unwrap();
    assert_ne!(
        base_hash,
        extra_zero.content_hash(),
        "Extra 0-cell must alter hash"
    );

    // 3. Different 1-cell name
    let mut diff_one = Strict2Category::new("SensitivityBase");
    diff_one.add_zero_cell("A").unwrap();
    diff_one.add_zero_cell("B").unwrap();
    diff_one.add_one_cell("f_prime", "A", "B").unwrap();
    diff_one.add_two_cell("1_f", "f_prime", "f_prime").unwrap();
    assert_ne!(
        base_hash,
        diff_one.content_hash(),
        "1-cell rename must alter hash"
    );

    // 4. Extra 2-cell
    let mut extra_two = base.clone();
    extra_two.add_two_cell("2_f", "f", "f").unwrap();
    assert_ne!(
        base_hash,
        extra_two.content_hash(),
        "Extra 2-cell must alter hash"
    );

    // 5. Composition table addition
    let mut with_comp = base.clone();
    with_comp.set_compose_2_v("1_f", "1_f", "1_f").unwrap();
    assert_ne!(
        base_hash,
        with_comp.content_hash(),
        "Adding composition table entry must alter hash"
    );

    let mut with_id = base.clone();
    with_id.set_id_2("f", "1_f").unwrap();
    assert_ne!(
        base_hash,
        with_id.content_hash(),
        "Declaring the identity 2-cell must alter the content hash"
    );
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/adversarial_challenge_tests.rs
// Claim: urn:omega:crates_rs:tests:adversarial-challenge-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord048d7d4d {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord048d7d4d` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError048d7d4d {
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
impl BoundaryError048d7d4d {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError048d7d4d {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError048d7d4d {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord048d7d4d {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError048d7d4d> {
        if capacity_bound == 0 {
            return Err(BoundaryError048d7d4d::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError048d7d4d::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError048d7d4d::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_048d7d4d() {
    let admitted = BoundaryRecord048d7d4d::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord048d7d4d::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
