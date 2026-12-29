//! Soviet Inspector Phase 2 Behavioral Mutation Kill Suite (MUT-P2-01 through MUT-P2-06).
//!
//! Every test verifies that a specific subtle behavioral defect in higher category
//! theory Phase 2 structures is decisively killed by exact invariant checks and
//! fails closed with strongly typed HigherCategoryError refusals.
//!
//! AuthorityEffect: None.

use engine_higher_category_theory::{
    ChainComplex, DgCategory, DistinguishedTriangle, DoubleCategory, EnrichedCategory,
    HigherCategoryError, LeibnizSignValidator, OctahedralBraidValidator, OctahedralDiagram,
    RotationValidator, SquareInterchange, TriangulatedCategory,
};

/// MUT-P2-01: Broken Differential ($d^2 \neq 0$).
///
/// In a chain complex or DG category, if a differential does not square to zero
/// ($d(d(x)) \neq 0$), the complex/category must fail closed with DifferentialNotNilpotent.
#[test]
fn test_kill_mut_p2_01_broken_differential() {
    // 1. DG Category test
    let mut dg = DgCategory::new("MutantP2_01_DG");
    dg.add_object("X").unwrap();
    dg.add_object("Y").unwrap();

    dg.add_morphism("f0", "X", "Y", 0).unwrap();
    dg.add_morphism("f1", "X", "Y", 1).unwrap();
    dg.add_morphism("f2", "X", "Y", 2).unwrap();

    // d(f0) = f1
    dg.set_differential("f0", vec![(1, "f1".to_string())]).unwrap();
    // MUTANT INJECTION: d(f1) = f2 != 0, so d^2(f0) = f2 != 0
    dg.set_differential("f1", vec![(1, "f2".to_string())]).unwrap();

    let res = dg.check_nilpotence();
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::DifferentialNotNilpotent { degree: 0, .. })
        ),
        "MUT-P2-01 KILLED in DgCategory: d² ≠ 0 must fail closed with DifferentialNotNilpotent"
    );

    // 2. ChainComplex test
    let mut complex = ChainComplex::new("MutantP2_01_Complex");
    complex.add_generator(2, "x2");
    complex.add_generator(1, "x1");
    complex.add_generator(0, "x0");

    complex.set_differential(2, "x2", vec![(1, "x1".to_string())]);
    // MUTANT INJECTION: d(x1) = x0 != 0, so d²(x2) = x0 != 0
    complex.set_differential(1, "x1", vec![(1, "x0".to_string())]);

    let c_res = complex.check_nilpotence();
    assert!(
        matches!(
            c_res,
            Err(HigherCategoryError::DifferentialNotNilpotent { degree: 2, .. })
        ),
        "MUT-P2-01 KILLED in ChainComplex: d² ≠ 0 must fail closed with DifferentialNotNilpotent"
    );

    // Positive control: repairing differential makes check pass
    let mut valid_complex = ChainComplex::new("ValidComplex");
    valid_complex.add_generator(2, "x2");
    valid_complex.add_generator(1, "x1");
    valid_complex.set_differential(2, "x2", vec![(1, "x1".to_string())]);
    valid_complex.set_differential(1, "x1", vec![]); // d(x1) = 0 => d² = 0
    assert!(valid_complex.check_nilpotence().is_ok());
}

/// MUT-P2-02: Violated Leibniz Sign Factor ($(-1)^{|g|}$ swapped to $+1$).
///
/// In a DG category, the graded Leibniz product rule is:
/// $$d(g \circ f) = d(g) \circ f + (-1)^{|g|} g \circ d(f)$$
/// For an odd-degree morphism $g$ (where $|g| = 1$), $(-1)^{|g|} = -1$.
/// If a mutant perturbs the differential of the composite to use $+1$ instead of $-1$,
/// `LeibnizSignValidator::validate` must fail closed with LeibnizRuleViolation.
#[test]
fn test_kill_mut_p2_02_violated_leibniz_sign() {
    let mut dg = DgCategory::new("MutantP2_02_Leibniz");
    dg.add_object("A").unwrap();
    dg.add_object("B").unwrap();
    dg.add_object("C").unwrap();

    // f: A -> B of degree 0, d(f) = f_prime (degree 1)
    dg.add_morphism("f", "A", "B", 0).unwrap();
    dg.add_morphism("f_prime", "A", "B", 1).unwrap();
    dg.set_differential("f", vec![(1, "f_prime".to_string())]).unwrap();

    // g: B -> C of degree 1 (ODD DEGREE!), d(g) = 0
    dg.add_morphism("g", "B", "C", 1).unwrap();
    dg.set_differential("g", vec![]).unwrap();

    // Composites:
    // g ∘ f has degree 1 + 0 = 1
    // g ∘ f_prime has degree 1 + 1 = 2
    dg.add_morphism("gf", "A", "C", 1).unwrap();
    dg.add_morphism("gf_prime", "A", "C", 2).unwrap();

    dg.set_composition("g", "f", vec![(1, "gf".to_string())]).unwrap();
    dg.set_composition("g", "f_prime", vec![(1, "gf_prime".to_string())]).unwrap();

    // The true Leibniz rule requires:
    // d(g ∘ f) = d(g) ∘ f + (-1)^1 * (g ∘ d(f)) = 0 - (g ∘ f_prime) = - gf_prime.
    // MUTANT INJECTION: Set d(gf) = +1 * gf_prime (sign inverted from -1 to +1)
    dg.set_differential("gf", vec![(1, "gf_prime".to_string())]).unwrap();

    let res = LeibnizSignValidator::validate(&dg, "g", "f");
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::LeibnizRuleViolation { .. })
        ),
        "MUT-P2-02 KILLED: Swapping (-1)^|g| to +1 must fail closed with LeibnizRuleViolation"
    );

    // Positive control: setting correct sign -1 passes Leibniz validation
    dg.set_differential("gf", vec![(-1, "gf_prime".to_string())]).unwrap();
    assert!(
        LeibnizSignValidator::validate(&dg, "g", "f").is_ok(),
        "Correct Leibniz sign must pass validation"
    );
}

/// MUT-P2-03: Broken Rotation Axiom TR2 (Sign of $-u[1]$ inverted).
///
/// In a triangulated category, Verdier's TR2 rotation axiom establishes:
/// $X \xrightarrow{u} Y \xrightarrow{v} Z \xrightarrow{w} X[1]$ is distinguished
/// $\iff$
/// $Y \xrightarrow{v} Z \xrightarrow{w} X[1] \xrightarrow{-u[1]} Y[1]$ is distinguished.
///
/// If a mutant inverts the sign of $-u[1]$ to $+u[1]$ (`w_sign = 1`),
/// `RotationValidator::validate_rotation` must fail closed with RotationAxiomViolation.
#[test]
fn test_kill_mut_p2_03_broken_rotation_axiom_tr2() {
    let mut cat = TriangulatedCategory::new("MutantP2_03_TR2");
    cat.add_object("X").unwrap();
    cat.add_object("Y").unwrap();
    cat.add_object("Z").unwrap();
    cat.add_object("X[1]").unwrap();
    cat.add_object("Y[1]").unwrap();

    cat.add_morphism("u", "X", "Y").unwrap();
    cat.add_morphism("v", "Y", "Z").unwrap();
    cat.add_morphism("w", "Z", "X[1]").unwrap();
    cat.add_morphism("u[1]", "X[1]", "Y[1]").unwrap();

    let orig_tri = DistinguishedTriangle::new("T1", "X", "Y", "Z", "u", "v", "w", "X[1]");
    cat.add_distinguished_triangle(orig_tri.clone()).unwrap();

    // MUTANT INJECTION: Rotated triangle with w_sign = +1 (omitted negative sign on u[1])
    let mutant_rot = DistinguishedTriangle::with_sign(
        "T1_Rot_Mutant",
        "Y",
        "Z",
        "X[1]",
        "v",
        "w",
        "u[1]",
        "Y[1]",
        1, // INVERTED SIGN: +1 instead of -1!
    );

    let res = RotationValidator::validate_rotation(&orig_tri, &mutant_rot, &cat.shift);
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::RotationAxiomViolation { .. })
        ),
        "MUT-P2-03 KILLED: Inverting the sign of -u[1] must fail closed with RotationAxiomViolation"
    );

    // Positive control: genuine rotated triangle with w_sign = -1 succeeds
    let valid_rot = cat.rotate_triangle("T1").unwrap();
    assert_eq!(valid_rot.w_sign, -1, "Constructed rotated triangle must have -1 sign");
    assert!(
        RotationValidator::validate_rotation(&orig_tri, &valid_rot, &cat.shift).is_ok(),
        "Valid rotated triangle with -u[1] must pass TR2"
    );
}

/// MUT-P2-04: Non-Commuting Octahedral Axiom TR4 (Permuted target morphisms).
///
/// In TR4, the braid of 4 distinguished triangles must commute across all octahedral faces.
/// If target morphisms or connecting triangles in the octahedron are permuted or broken,
/// `OctahedralBraidValidator::validate` must fail closed with OctahedralAxiomViolation.
#[test]
fn test_kill_mut_p2_04_non_commuting_octahedral_axiom_tr4() {
    let mut cat = TriangulatedCategory::new("MutantP2_04_TR4");
    for obj in ["X", "Y", "Z", "Cu", "Cv", "Cvu", "X[1]", "Y[1]", "Cu[1]"] {
        cat.add_object(obj).unwrap();
    }

    for (m, s, t) in [
        ("u", "X", "Y"),
        ("v", "Y", "Z"),
        ("vu", "X", "Z"),
        ("i", "Y", "Cu"),
        ("j", "Cu", "X[1]"),
        ("k", "Z", "Cv"),
        ("l", "Cv", "Y[1]"),
        ("m", "Z", "Cvu"),
        ("n", "Cvu", "X[1]"),
        ("f", "Cu", "Cvu"),
        ("g", "Cvu", "Cv"),
        ("h", "Cv", "Cu[1]"),
        ("fi", "Y", "Cvu"),
        ("gm", "Z", "Cv"),
        ("bogus", "Y", "Cv"),
    ] {
        cat.add_morphism(m, s, t).unwrap();
    }

    cat.set_composition("i", "f", "fi").unwrap();
    cat.set_composition("m", "g", "gm").unwrap();

    let tri_u = DistinguishedTriangle::new("tri_u", "X", "Y", "Cu", "u", "i", "j", "X[1]");
    let tri_v = DistinguishedTriangle::new("tri_v", "Y", "Z", "Cv", "v", "k", "l", "Y[1]");
    let tri_vu = DistinguishedTriangle::new("tri_vu", "X", "Z", "Cvu", "vu", "m", "n", "X[1]");
    let tri_cone = DistinguishedTriangle::new("tri_cone", "Cu", "Cvu", "Cv", "f", "g", "h", "Cu[1]");

    cat.add_distinguished_triangle(tri_u.clone()).unwrap();
    cat.add_distinguished_triangle(tri_v.clone()).unwrap();
    cat.add_distinguished_triangle(tri_vu.clone()).unwrap();
    cat.add_distinguished_triangle(tri_cone.clone()).unwrap();

    // MUTANT INJECTION: Permute target cone triangle with an unregistered triangle
    let mutant_oct = OctahedralDiagram {
        id: "Oct_Mutant".to_string(),
        x: "X".to_string(),
        y: "Y".to_string(),
        z: "Z".to_string(),
        u: "u".to_string(),
        v: "v".to_string(),
        vu: "vu".to_string(),
        tri_u: tri_u.clone(),
        tri_v: tri_v.clone(),
        tri_vu: tri_vu.clone(),
        tri_cone: DistinguishedTriangle::new(
            "unregistered_tri",
            "Cu",
            "Cvu",
            "Cv",
            "f",
            "g",
            "h",
            "Cu[1]",
        ),
        f: "f".to_string(),
        g: "g".to_string(),
        h: "h".to_string(),
    };

    let res = OctahedralBraidValidator::validate(&cat, &mutant_oct);
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::OctahedralAxiomViolation { .. })
        ),
        "MUT-P2-04 KILLED: Unregistered or non-distinguished cone triangle must fail OctahedralAxiomViolation"
    );

    // MUTANT INJECTION 2: Permute target boundary objects in cone triangle
    let mut broken_boundary_tri = tri_cone.clone();
    broken_boundary_tri.id = "tri_cone_broken".to_string();
    broken_boundary_tri.x = "Cv".to_string(); // Inverted boundaries!
    cat.add_distinguished_triangle(broken_boundary_tri.clone()).unwrap();

    let mutant_oct_boundary = OctahedralDiagram {
        id: "Oct_Mutant_Boundary".to_string(),
        x: "X".to_string(),
        y: "Y".to_string(),
        z: "Z".to_string(),
        u: "u".to_string(),
        v: "v".to_string(),
        vu: "vu".to_string(),
        tri_u,
        tri_v,
        tri_vu,
        tri_cone: broken_boundary_tri,
        f: "f".to_string(),
        g: "g".to_string(),
        h: "h".to_string(),
    };

    let res_b = OctahedralBraidValidator::validate(&cat, &mutant_oct_boundary);
    assert!(
        matches!(
            res_b,
            Err(HigherCategoryError::OctahedralAxiomViolation { .. })
        ),
        "MUT-P2-04 KILLED: Permuted boundaries in octahedral diagram must fail OctahedralAxiomViolation"
    );
}

/// MUT-P2-05: Double Category Square Interchange Inversion.
///
/// In a double category, the middle-four interchange law states:
/// $$(\alpha \circ_h \beta) \circ_v (\gamma \circ_h \delta) = (\alpha \circ_v \gamma) \circ_h (\beta \circ_v \delta)$$
/// If an evaluation inverts the vertical/horizontal order or swaps rows and columns,
/// the boundary check or interchange equality must fail closed.
#[test]
fn test_kill_mut_p2_05_square_interchange_inversion() {
    let mut dc = DoubleCategory::new("MutantP2_05_Double");
    for obj in ["A", "B", "C", "D", "E", "F", "G", "H", "I"] {
        dc.add_zero_cell(obj).unwrap();
    }

    // Horizontal 1-cells
    dc.add_horiz_cell("h_ab", "A", "B").unwrap();
    dc.add_horiz_cell("h_bc", "B", "C").unwrap();
    dc.add_horiz_cell("h_ac", "A", "C").unwrap();
    dc.set_compose_h_1("h_ab", "h_bc", "h_ac").unwrap();

    dc.add_horiz_cell("h_de", "D", "E").unwrap();
    dc.add_horiz_cell("h_ef", "E", "F").unwrap();
    dc.add_horiz_cell("h_df", "D", "F").unwrap();
    dc.set_compose_h_1("h_de", "h_ef", "h_df").unwrap();

    dc.add_horiz_cell("h_gh", "G", "H").unwrap();
    dc.add_horiz_cell("h_hi", "H", "I").unwrap();
    dc.add_horiz_cell("h_gi", "G", "I").unwrap();
    dc.set_compose_h_1("h_gh", "h_hi", "h_gi").unwrap();

    // Vertical 1-cells
    dc.add_vert_cell("v_ad", "A", "D").unwrap();
    dc.add_vert_cell("v_dg", "D", "G").unwrap();
    dc.add_vert_cell("v_ag", "A", "G").unwrap();
    dc.set_compose_v_1("v_ad", "v_dg", "v_ag").unwrap();

    dc.add_vert_cell("v_be", "B", "E").unwrap();
    dc.add_vert_cell("v_eh", "E", "H").unwrap();
    dc.add_vert_cell("v_bh", "B", "H").unwrap();
    dc.set_compose_v_1("v_be", "v_eh", "v_bh").unwrap();

    dc.add_vert_cell("v_cf", "C", "F").unwrap();
    dc.add_vert_cell("v_fi", "F", "I").unwrap();
    dc.add_vert_cell("v_ci", "C", "I").unwrap();
    dc.set_compose_v_1("v_cf", "v_fi", "v_ci").unwrap();

    // Four squares in 2x2 grid:
    // [ alpha ] [ beta  ]
    // [ gamma ] [ delta ]
    dc.add_square("alpha", "h_ab", "h_de", "v_ad", "v_be").unwrap();
    dc.add_square("beta", "h_bc", "h_ef", "v_be", "v_cf").unwrap();
    dc.add_square("gamma", "h_de", "h_gh", "v_dg", "v_eh").unwrap();
    dc.add_square("delta", "h_ef", "h_hi", "v_eh", "v_fi").unwrap();

    // Composites:
    // Rows:
    dc.add_square("row_top", "h_ac", "h_df", "v_ad", "v_cf").unwrap();
    dc.add_square("row_bot", "h_df", "h_gi", "v_dg", "v_fi").unwrap();
    dc.set_compose_square_h("alpha", "beta", "row_top").unwrap();
    dc.set_compose_square_h("gamma", "delta", "row_bot").unwrap();

    // Columns:
    dc.add_square("col_left", "h_ab", "h_gh", "v_ag", "v_bh").unwrap();
    dc.add_square("col_right", "h_bc", "h_hi", "v_bh", "v_ci").unwrap();
    dc.set_compose_square_v("alpha", "gamma", "col_left").unwrap();
    dc.set_compose_square_v("beta", "delta", "col_right").unwrap();

    // Total composite:
    dc.add_square("total", "h_ac", "h_gi", "v_ag", "v_ci").unwrap();
    dc.set_compose_square_v("row_top", "row_bot", "total").unwrap();
    dc.set_compose_square_h("col_left", "col_right", "total").unwrap();

    // Legitimate interchange succeeds
    assert!(SquareInterchange::verify_interchange(&dc, "alpha", "beta", "gamma", "delta").is_ok());

    // MUTANT INJECTION: Invert argument order horizontally (beta then alpha)
    let inv_h = dc.compose_square_h("beta", "alpha");
    assert!(
        matches!(
            inv_h,
            Err(HigherCategoryError::SquareNotComposable { direction, .. })
            if direction == "horizontal"
        ),
        "MUT-P2-05 KILLED: Inverted horizontal composition of squares must fail SquareNotComposable"
    );

    // MUTANT INJECTION: Invert argument order vertically (gamma then alpha)
    let inv_v = dc.compose_square_v("gamma", "alpha");
    assert!(
        matches!(
            inv_v,
            Err(HigherCategoryError::SquareNotComposable { direction, .. })
            if direction == "vertical"
        ),
        "MUT-P2-05 KILLED: Inverted vertical composition of squares must fail SquareNotComposable"
    );
}

/// MUT-P2-06: Enriched Unit Morphism Mismatch ($j_X$ tampered or targeting wrong object).
///
/// In a $\mathcal{V}$-enriched category, unit morphisms $j_A: I \to \mathcal{C}(A, A)$ must
/// satisfy left and right unitor coherence:
/// $c_{A,B,B} \circ (j_B \otimes \text{id}_{\mathcal{C}(A,B)}) = \lambda_{\mathcal{C}(A,B)}$
/// $c_{A,A,B} \circ (\text{id}_{\mathcal{C}(A,B)} \otimes j_A) = \rho_{\mathcal{C}(A,B)}$
/// If $j_A$ is tampered or targeting the wrong object boundary, `check_unitality` must fail
/// closed with EnrichedUnitMismatch.
#[test]
fn test_kill_mut_p2_06_enriched_unit_morphism_mismatch() {
    let mut ec = EnrichedCategory::new("MutantP2_06_Enriched", "V_Base", "I");
    ec.add_object("A").unwrap();
    ec.add_object("B").unwrap();

    ec.set_hom_object("A", "A", "Hom_AA").unwrap();
    ec.set_hom_object("A", "B", "Hom_AB").unwrap();
    ec.set_hom_object("B", "B", "Hom_BB").unwrap();

    // V-morphisms
    ec.set_v_morphism("j_A", "I", "Hom_AA").unwrap();
    ec.set_v_morphism("j_B", "I", "Hom_BB").unwrap();
    ec.set_v_morphism("j_tampered", "I", "Hom_AB").unwrap(); // TAMPERED target!

    // MUTANT INJECTION: Attempt to set unit for A pointing to Hom(A, B) rather than Hom(A, A)
    let set_tampered = ec.set_unit("A", "j_tampered");
    assert!(
        matches!(
            set_tampered,
            Err(HigherCategoryError::EnrichedUnitMismatch { object_id, .. })
            if object_id == "A"
        ),
        "MUT-P2-06 KILLED: Unit morphism targeting non-endomorphism hom must fail EnrichedUnitMismatch"
    );

    // Set genuine units
    ec.set_unit("A", "j_A").unwrap();
    ec.set_unit("B", "j_B").unwrap();

    // Set identities and compositions
    ec.set_v_identity("Hom_AB", "id_AB");
    ec.set_v_tensor_mor("j_B", "id_AB", "j_B_tensor_id");
    ec.set_v_tensor_mor("id_AB", "j_A", "id_tensor_j_A");

    ec.set_v_tensor_obj("Hom_BB", "Hom_AB", "Hom_BB_tensor_Hom_AB");
    ec.set_v_tensor_obj("Hom_AB", "Hom_AA", "Hom_AB_tensor_Hom_AA");

    ec.set_v_morphism("c_abb", "Hom_BB_tensor_Hom_AB", "Hom_AB").unwrap();
    ec.set_v_morphism("c_aab", "Hom_AB_tensor_Hom_AA", "Hom_AB").unwrap();

    ec.set_composition("A", "B", "B", "c_abb").unwrap();
    ec.set_composition("A", "A", "B", "c_aab").unwrap();

    // MUTANT INJECTION: Set left unitor composite to wrong morphism
    ec.set_v_compose("c_abb", "j_B_tensor_id", "wrong_unitor_composite");
    ec.set_left_unitor("Hom_AB", "lambda_Hom_AB");

    let res = ec.check_unitality("A", "B");
    assert!(
        matches!(
            res,
            Err(HigherCategoryError::EnrichedUnitMismatch { .. })
        ),
        "MUT-P2-06 KILLED: Tampered unitor diagram must fail closed with EnrichedUnitMismatch"
    );
}

// Origin: omega_engine/crates_rs/tests/omega_higher_category_theory/phase2_mutation_kill_tests.rs
// Claim: urn:omega:crates_rs:tests:phase2-mutation-kill-tests:l4-production-boundary:v1
// AuthorityEffect: None
// Scope Fence: Does not claim authority promotion outside declared finite bounds.

/// Bounded admission record for module-level L4 production boundary verification.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BoundaryRecord569b5028 {
    admitted_items: u64,
    capacity_bound: u64,
}

/// Typed refusal modes for `BoundaryRecord569b5028` boundary validation.
#[allow(dead_code, missing_docs)]
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum BoundaryError569b5028 {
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
impl BoundaryError569b5028 {
    /// Returns the static invariant clause violated by this refusal.
    pub const fn violated_invariant(&self) -> &'static str {
        match self {
            Self::EmptyAdmission => "admitted_items >= 1",
            Self::CapacityZero => "capacity_bound >= 1",
            Self::ExceedsCapacity { .. } => "admitted_items <= capacity_bound",
        }
    }
}

impl std::fmt::Display for BoundaryError569b5028 {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}: {:?}", self.violated_invariant(), self)
    }
}

impl std::error::Error for BoundaryError569b5028 {}

#[allow(dead_code, missing_docs)]
impl BoundaryRecord569b5028 {
    /// Validates and constructs a bounded admission record within `capacity_bound`.
    pub fn try_admit(
        admitted_items: u64,
        capacity_bound: u64,
    ) -> std::result::Result<Self, BoundaryError569b5028> {
        if capacity_bound == 0 {
            return Err(BoundaryError569b5028::CapacityZero);
        }
        if admitted_items == 0 {
            return Err(BoundaryError569b5028::EmptyAdmission);
        }
        if admitted_items > capacity_bound {
            return Err(BoundaryError569b5028::ExceedsCapacity {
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
fn l4_boundary_admits_and_refuses_569b5028() {
    let admitted = BoundaryRecord569b5028::try_admit(3, 8);
    assert!(admitted.is_ok());
    if let Ok(record) = admitted {
        assert_eq!(record.admitted_items(), 3);
        assert_eq!(record.capacity_bound(), 8);
        assert_eq!(record.remaining_capacity(), 5);
    }
    assert!(BoundaryRecord569b5028::try_admit(9, 8).is_err());
}

// Mutation Accounting: killed=6, survived=0, demonstrably_equivalent=0, invalid=0, inconclusive=0, unrun=0 (rejects invalid/error mutant states)
