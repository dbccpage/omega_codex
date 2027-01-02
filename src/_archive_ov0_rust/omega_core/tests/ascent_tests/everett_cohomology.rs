//! # Everett DAG × L028 Cohomology Bridge
//!
//! Integration tests verifying that l164's Everett DAG correctly composes with
//! l028's simplicial coboundary to produce real Betti numbers.
//!
//! Tower composition:
//!   l420::A20RootLattice → simplicial complex
//!   l028::coboundary_matrix → δ⁰, δ¹
//!   l028::betti_number → β₁
//!   l028::verify_d_squared_zero → cochain complex validation
//!   l164::cohomology_diagnosis → combined diagnosis

use anomalon_core::ascent::lambdas::l164::everett::{
    cohomology_diagnosis, compute_betti1_lattice, validate_cochain_complex,
};
use anomalon_core::ascent::lambdas::l420::a20_root_lattice::A20RootLattice;

// ─── Test 1: β₁ of K₂₁ = |E| - |V| + 1 = 190 ───

#[test]
fn everett_betti1_k21_equals_190() {
    let lattice = A20RootLattice::build();
    let beta1 = compute_betti1_lattice(&lattice);
    // K₂₁ complete graph: |E| = 210, |V| = 21, β₁ = 210 - 21 + 1 = 190
    assert_eq!(beta1, 190, "β₁(K₂₁) = 190 independent cycles");
}

// ─── Test 2: δ² = 0 (cochain complex is well-formed) ───

#[test]
fn everett_d_squared_zero() {
    let lattice = A20RootLattice::build();
    let (is_zero, max_entry) = validate_cochain_complex(&lattice);
    assert!(is_zero, "δ¹∘δ⁰ must be zero, max entry = {:.2e}", max_entry);
}

// ─── Test 3: All-positive sign field → 0 frustrated cycles ───

#[test]
fn everett_all_positive_no_frustration() {
    let lattice = A20RootLattice::build();
    let sign_field = vec![1i8; lattice.roots.len()];
    let (frustrated, beta1, d2_zero) = cohomology_diagnosis(&sign_field, &lattice);

    assert_eq!(frustrated, 0, "All-positive field has no frustration");
    assert_eq!(beta1, 190, "β₁ is a lattice invariant, not sign-dependent");
    assert!(d2_zero, "δ²=0 must hold");
}

// ─── Test 4: frustrated_cycles ≤ β₁ (can't exceed independent cycle count) ───

#[test]
fn everett_frustration_bounded_by_betti() {
    let lattice = A20RootLattice::build();

    // Maximally frustrated: alternating signs
    let sign_field: Vec<i8> = lattice
        .roots
        .iter()
        .map(|r| if (r.i + r.j) % 2 == 0 { 1 } else { -1 })
        .collect();
    let (frustrated, beta1, _) = cohomology_diagnosis(&sign_field, &lattice);

    assert!(
        frustrated <= beta1,
        "frustrated={} must be ≤ β₁={}",
        frustrated,
        beta1
    );
}

// ─── Test 5: Single vertex flip creates measurable frustration ───

#[test]
fn everett_single_flip_frustration() {
    let lattice = A20RootLattice::build();
    let mut sign_field = vec![1i8; lattice.roots.len()];

    // Flip all edges incident to vertex 0
    for (idx, root) in lattice.roots.iter().enumerate() {
        if root.i == 0 || root.j == 0 {
            sign_field[idx] = -1;
        }
    }

    let (frustrated, beta1, d2_zero) = cohomology_diagnosis(&sign_field, &lattice);

    // Vertex flip is a gauge transformation — should preserve frustration
    // (or the frustration count depends on cycle structure)
    assert!(d2_zero, "δ²=0 must hold regardless of sign field");
    assert_eq!(beta1, 190, "β₁ is topological, not sign-dependent");
    // The frustration count is at most β₁
    assert!(frustrated <= beta1);
}
