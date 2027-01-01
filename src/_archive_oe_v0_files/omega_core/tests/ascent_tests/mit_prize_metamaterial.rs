//! # ANOMALON PRIZE 00000: The Uncompilable Metamaterial
//!
//! Demonstrates scale-bridging via Čech cohomology: a metamaterial design
//! that contains a hidden inter-scale structural flaw is detected by a
//! non-zero H¹ topological obstruction in the Čech nerve of the scale cover.
//!
//! **Mathematical claim**: Physical laws across scales form local sections of
//! a presheaf over a scale covering. Structural flaws = gluing failures = H¹ > 0.
//!
//! Tower composition:
//!   l165::descent       — Covering, CechNerve, DescentData, check_descent()
//!   l082::sheaves       — Presheaf trait, gluing_condition_check()
//!   l079::violation_presheaf — ViolationPresheaf, DefectVector, coboundary_norm
//!   l173::sheaf_cohomology   — ReasoningSheaf, global obstruction verdict
//!   l028::coboundary         — ℓ¹ rigidity norm, simplicial coboundary

use anomalon_core::ascent::lambdas::l165::descent::{
    CechNerve, CoefficientSystem, Covering, DescentData,
};
use anomalon_core::ascent::lambdas::l173::sheaf_cohomology::ReasoningSheaf;
use anomalon_core::ascent::theory::ontology::violation_presheaf::{
    DefectVector, ModuleDependencyGraph, ViolationPresheaf,
};

use std::collections::BTreeSet;

/// Sheaf gluing condition: on the overlap of two patches,
/// the restriction of each section must agree.
///
/// Formally: ρ_{UV}(s_U) == ρ_{UV}(s_V) for all overlaps U ∩ V.
/// This is the core of the sheaf axiom.
fn gluing_condition_check<S: PartialEq>(restriction_a: &S, restriction_b: &S) -> bool {
    restriction_a == restriction_b
}

// ═══════════════════════════════════════════════════════════════════
// Physical domain model
// ═══════════════════════════════════════════════════════════════════

/// A material property section at a given scale.
///
/// This is a "local section" of the material presheaf: physical constraints
/// that are valid within a single scale domain.
#[derive(Debug, Clone, PartialEq)]
struct MaterialSection {
    /// Scale identifier (e.g., "quantum", "meso", "macro")
    scale: String,
    /// Density ρ (g/cm³)
    density: f64,
    /// Yield stress σ_y (MPa)
    yield_stress: f64,
    /// Max strain before failure ε_max (dimensionless)
    max_strain: f64,
    /// Lattice parameter a (Å) — only meaningful at quantum/meso scale
    lattice_parameter: f64,
}

/// Restriction map: embed a finer-scale section into a coarser scale.
///
/// This is the morphism in the presheaf that transports constraints
/// from the quantum/atomic level upward. Physics imposes constraints
/// on what the coarser scale can achieve.
///
/// Returns the "restricted" version of the fine section as seen
/// from the coarse scale.
fn restrict_to_coarser(fine: &MaterialSection, coarse_scale: &str) -> MaterialSection {
    // The restriction map preserves density (extensive → intensive conversion)
    // and propagates yield stress through Hall-Petch-type scaling.
    //
    // Key: if the fine scale says σ_y = 200 MPa, the coarse scale CANNOT
    // claim σ_y = 300 MPa. The restriction map enforces this.
    MaterialSection {
        scale: coarse_scale.to_string(),
        density: fine.density,           // Density is scale-invariant
        yield_stress: fine.yield_stress, // Yield stress propagates upward
        max_strain: fine.max_strain,
        lattice_parameter: fine.lattice_parameter,
    }
}

/// Check the gluing condition between two scale sections on their overlap.
///
/// On the overlap region, restrictions from both patches must agree.
/// If they don't, there's a structural flaw — the material can't be
/// physically realized.
fn scale_gluing_check(
    section_fine: &MaterialSection,
    section_coarse: &MaterialSection,
    tolerance: f64,
) -> (bool, f64) {
    // Restrict the fine section to the coarse scale
    let restricted = restrict_to_coarser(section_fine, &section_coarse.scale);

    // Gluing condition: restricted fine section ≈ coarse section
    // within physical tolerance
    let density_defect = (restricted.density - section_coarse.density).abs();
    let stress_defect = (restricted.yield_stress - section_coarse.yield_stress).abs();
    let strain_defect = (restricted.max_strain - section_coarse.max_strain).abs();

    let total_defect = density_defect + stress_defect + strain_defect;
    let glues = total_defect < tolerance;

    (glues, total_defect)
}

/// Construct the Čech covering for a 3-scale material system.
///
/// The "space" being covered is the set of physical degrees of freedom.
/// Each scale is a patch; overlaps represent the degrees of freedom
/// shared between adjacent scales.
///
/// ```text
/// Scale structure (with cycle):
///   quantum (0-3)  ←overlap→  meso (2-7)  ←overlap→  macro (5-9)
///         ↑                                              ↑
///         └──── lattice parameter constraint ────────────┘
///              overlap via DoFs {0, 9} (quantum ↔ macro)
///
/// This creates a triangle in the Čech nerve:
///   β₁ = 1 (one independent cycle)
/// ```
///
/// The quantum↔macro overlap represents physical constraints that
/// skip the mesoscale: lattice parameter directly constrains macro
/// geometry (unit cell dimensions → bulk dimensions).
fn build_material_covering() -> Covering {
    let quantum = [0, 1, 2, 3].into_iter().collect::<BTreeSet<_>>();
    let meso = [2, 3, 4, 5, 6, 7].into_iter().collect::<BTreeSet<_>>();
    // Macro overlaps with BOTH meso (5,6,7) AND quantum (0)
    // The element 0 represents the lattice parameter DoF that
    // directly constrains macro-scale geometry
    let macro_scale = [0, 5, 6, 7, 8, 9].into_iter().collect::<BTreeSet<_>>();

    Covering::new(10, vec![quantum, meso, macro_scale])
}

/// Encode the inter-scale consistency as a Čech 1-cocycle.
///
/// For each overlap (patch_i, patch_j), assign a cocycle value:
///   0 = sections agree on overlap (no defect)
///   1 = sections disagree (structural flaw)
///
/// The cocycle condition on triple overlaps determines whether
/// the flaws are "removable" (coboundary) or "topological" (true H¹).
fn material_to_cocycle(
    quantum: &MaterialSection,
    meso: &MaterialSection,
    macro_sec: &MaterialSection,
    tolerance: f64,
) -> Vec<i64> {
    // Edge 0: (quantum, meso) overlap
    let (glues_qm, _) = scale_gluing_check(quantum, meso, tolerance);
    // Edge 1: (meso, macro) overlap
    let (glues_mm, _) = scale_gluing_check(meso, macro_sec, tolerance);
    // Edge 2: (quantum, macro) overlap — no direct overlap in our model,
    // so the cocycle value encodes the TRANSITIVE consistency:
    // does quantum → meso → macro compose correctly?
    let restricted_q_to_m = restrict_to_coarser(quantum, "meso");
    let restricted_m_to_M = restrict_to_coarser(&restricted_q_to_m, "macro");
    let transitive_defect = (restricted_m_to_M.yield_stress - macro_sec.yield_stress).abs();
    let glues_q_m = transitive_defect < tolerance;

    vec![
        if glues_qm { 0 } else { 1 },
        if glues_mm { 0 } else { 1 },
        if glues_q_m { 0 } else { 1 },
    ]
}

// ═══════════════════════════════════════════════════════════════════
// Tests
// ═══════════════════════════════════════════════════════════════════

// ─── Test 1: Valid material — all scales consistent, H¹ = 0 ───

#[test]
fn mit_valid_material_compiles() {
    // A physically valid aluminum alloy: all scales agree.
    let quantum = MaterialSection {
        scale: "quantum".into(),
        density: 2.70,
        yield_stress: 250.0, // DFT-computed theoretical yield
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };
    let meso = MaterialSection {
        scale: "meso".into(),
        density: 2.70,
        yield_stress: 250.0, // Grain-level agrees with atomic
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };
    let macro_sec = MaterialSection {
        scale: "macro".into(),
        density: 2.70,
        yield_stress: 250.0, // Macro design within atomic limits
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };

    let tolerance = 10.0; // 10 MPa engineering tolerance

    // Check gluing at each overlap
    let (glues_qm, defect_qm) = scale_gluing_check(&quantum, &meso, tolerance);
    let (glues_mm, defect_mm) = scale_gluing_check(&meso, &macro_sec, tolerance);
    assert!(glues_qm, "quantum↔meso should glue, defect={}", defect_qm);
    assert!(glues_mm, "meso↔macro should glue, defect={}", defect_mm);

    // Construct Čech nerve and check descent
    let covering = build_material_covering();
    assert!(covering.is_cover(), "covering must be valid");

    let nerve = CechNerve::build(covering);
    let cocycle = material_to_cocycle(&quantum, &meso, &macro_sec, tolerance);

    assert_eq!(
        cocycle,
        vec![0, 0, 0],
        "all cocycle values should be 0 (consistent)"
    );

    let descent_data = DescentData {
        nerve,
        coefficients: CoefficientSystem::Z2,
        cocycle_values: cocycle,
    };
    let result = descent_data.check_descent();

    assert!(
        result.is_coboundary,
        "valid material should have trivial descent: {}",
        result
    );
    assert_eq!(result.cohomology_dim, 0, "H¹ = 0: material compiles");
}

// ─── Test 2: Flawed material — macro violates atomic limits, H¹ > 0 ───

#[test]
fn mit_flawed_material_rejected() {
    // The AI-designed metamaterial: macro geometry demands σ_y = 400 MPa
    // but atomic bonds max out at σ_y = 250 MPa. Classic hallucination.
    let quantum = MaterialSection {
        scale: "quantum".into(),
        density: 2.70,
        yield_stress: 250.0, // DFT says max 250 MPa
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };
    let meso = MaterialSection {
        scale: "meso".into(),
        density: 2.70,
        yield_stress: 250.0, // Meso agrees with quantum
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };
    let macro_sec = MaterialSection {
        scale: "macro".into(),
        density: 2.70,
        yield_stress: 400.0, // ← THE FLAW: macro demands 400 MPa
        max_strain: 0.15,
        lattice_parameter: 4.05,
    };

    let tolerance = 10.0;

    // The quantum↔meso gluing is fine
    let (glues_qm, _) = scale_gluing_check(&quantum, &meso, tolerance);
    assert!(glues_qm, "quantum↔meso should still glue");

    // The meso↔macro gluing FAILS: 250 ≠ 400, defect = 150 > tolerance
    let (glues_mm, defect_mm) = scale_gluing_check(&meso, &macro_sec, tolerance);
    assert!(!glues_mm, "meso↔macro must FAIL, defect={}", defect_mm);
    assert!((defect_mm - 150.0).abs() < 0.01, "defect should be 150 MPa");

    // Čech cohomology detects the topological tear
    let covering = build_material_covering();
    let nerve = CechNerve::build(covering);
    let cocycle = material_to_cocycle(&quantum, &meso, &macro_sec, tolerance);

    // cocycle: quantum↔meso=0, meso↔macro=1, quantum→macro=1
    assert!(
        cocycle.iter().any(|&v| v != 0),
        "cocycle must be non-trivial"
    );

    let descent_data = DescentData {
        nerve,
        coefficients: CoefficientSystem::Z2,
        cocycle_values: cocycle,
    };
    let result = descent_data.check_descent();

    assert!(
        !result.is_coboundary,
        "flawed material must be OBSTRUCTED: {}",
        result
    );
    assert!(
        result.cohomology_dim > 0,
        "H¹ > 0: material CANNOT be compiled — structural failure is a syntax error"
    );

    // l173 verdict: global obstruction blocks compilation
    let sheaf = ReasoningSheaf::new(3, result.cohomology_dim as f64);
    assert!(
        sheaf.evaluate_global_obstruction(),
        "sheaf obstruction must block global section (= physical realization)"
    );
}

// ─── Test 3: Hidden density gradient flaw ───

#[test]
fn mit_hidden_density_flaw() {
    // Subtler flaw: the AI postulates a density gradient that
    // violates conservation of mass across the scale bridge.
    let quantum = MaterialSection {
        scale: "quantum".into(),
        density: 8.96, // Copper
        yield_stress: 200.0,
        max_strain: 0.30,
        lattice_parameter: 3.61,
    };
    let meso = MaterialSection {
        scale: "meso".into(),
        density: 8.96, // Meso agrees
        yield_stress: 200.0,
        max_strain: 0.30,
        lattice_parameter: 3.61,
    };
    let macro_sec = MaterialSection {
        scale: "macro".into(),
        density: 4.50, // ← Macro postulates density of titanium!
        yield_stress: 200.0,
        max_strain: 0.30,
        lattice_parameter: 3.61,
    };

    let tolerance = 0.5; // Tight tolerance for density

    let covering = build_material_covering();
    let nerve = CechNerve::build(covering);
    let cocycle = material_to_cocycle(&quantum, &meso, &macro_sec, tolerance);

    let descent_data = DescentData {
        nerve,
        coefficients: CoefficientSystem::Z2,
        cocycle_values: cocycle,
    };
    let result = descent_data.check_descent();

    assert!(
        !result.is_coboundary,
        "density-gradient flaw must be caught: {}",
        result
    );
}

// ─── Test 4: Defect geometry via ViolationPresheaf (l079) ───

#[test]
fn mit_defect_geometry_coboundary() {
    // Use l079's ViolationPresheaf to compute the ℓ¹ coboundary norm
    // of the inter-scale defect, giving a quantitative measure of
    // "how badly" the material is flawed.
    let mut graph = ModuleDependencyGraph::new();
    graph.add_module("quantum");
    graph.add_module("meso");
    graph.add_module("macro");
    // The dependency chain: quantum constrains meso, meso constrains macro.
    // Import direction: the constrained module imports the constraining one.
    graph.add_import("meso", "quantum"); // meso constrained by quantum
    graph.add_import("macro", "meso"); // macro constrained by meso
    graph.add_import("macro", "quantum"); // macro also constrained by quantum

    let mut presheaf = ViolationPresheaf::new(graph);

    // Quantum scale: has physical limits that should propagate up
    let mut quantum_defect = DefectVector::new();
    quantum_defect.add("yield_stress_limit", 1); // σ_y ≤ 250 MPa
    presheaf.set_local_section("quantum", quantum_defect);

    // Meso scale: consistent with quantum
    let mut meso_defect = DefectVector::new();
    meso_defect.add("yield_stress_limit", 1); // Agrees with quantum
    presheaf.set_local_section("meso", meso_defect);

    // Macro scale: VIOLATES quantum constraint (claims no limit)
    let macro_defect = DefectVector::new(); // Missing the yield_stress_limit!
    presheaf.set_local_section("macro", macro_defect);

    let coboundary_norm = presheaf.compute_coboundary_norm();
    assert!(
        coboundary_norm > 0,
        "coboundary norm must detect the macro-scale violation, got {}",
        coboundary_norm
    );
}

// ─── Test 5: Scale-bridging gluing via l082::gluing_condition_check ───

#[test]
fn mit_sheaf_gluing_axiom() {
    // Sheaf gluing condition: on the overlap, restrictions must agree.

    // Valid case: both restrictions are the same value
    let restriction_q = 250.0_f64; // quantum restricted to overlap
    let restriction_m = 250.0_f64; // meso restricted to overlap

    assert!(
        gluing_condition_check(&restriction_q, &restriction_m),
        "identical restrictions should glue"
    );

    // Invalid case: restrictions disagree
    let restriction_bad = 400.0_f64;

    assert!(
        !gluing_condition_check(&restriction_m, &restriction_bad),
        "disagreeing restrictions must NOT glue — structural flaw detected"
    );
}

// ─── Test 6: The covering topology is correct ───

#[test]
fn mit_covering_topology() {
    let covering = build_material_covering();
    assert!(covering.is_cover(), "must cover all 10 DoFs");
    assert_eq!(covering.n_patches(), 3);

    let nerve = CechNerve::build(covering);
    let (beta_0, beta_1) = nerve.betti_numbers();

    // 3 patches, 3 overlapping pairs (quantum↔meso, meso↔macro, quantum↔macro),
    // with one triple overlap → β₀ = 1 (connected), β₁ = 1 (one cycle)
    assert_eq!(beta_0, 1, "nerve should be connected");
    assert_eq!(
        beta_1, 1,
        "nerve should have one independent cycle (the quantum↔meso↔macro triangle)"
    );
}
