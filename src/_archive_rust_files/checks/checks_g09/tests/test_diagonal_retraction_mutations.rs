//! Statement mutations of `BornObserver.DiagonalRetraction` (DER-12400) that must fail to
//! compile.
//!
//! Each row makes a definition, a hypothesis or a conclusion false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_inclusion_keeps_off_diagonal_ones",
        "def incl {n : Nat} (p : Fin n → GaussInt) : Mat n := fun j k => if j = k then p j else gzero",
        "def incl {n : Nat} (p : Fin n → GaussInt) : Mat n := fun j k => if j = k then p j else ⟨1, 0⟩",
    ),
    (
        "M02_phase_invariance_without_unit_phases",
        "theorem cexp_phase_invariant {n : Nat} (g : Fin n → GaussInt) (hg : ∀ j, GaussInt.norm (g j) = 1)",
        "theorem cexp_phase_invariant {n : Nat} (g : Fin n → GaussInt) (hg : ∀ j, 0 ≤ GaussInt.norm (g j))",
    ),
    (
        "M03_phase_sum_without_its_count",
        "      (G.elems.length : Int) ^ n * (cexp rho j k).re ∧",
        "      (cexp rho j k).re ∧",
    ),
    (
        "M04_phase_sum_determines_without_a_nonempty_list",
        "theorem phase_sum_determines_cexp (G : PhaseList) (hG : G.elems ≠ []) (n : Nat) (rho sigma : Mat n)",
        "theorem phase_sum_determines_cexp (G : PhaseList) (hG : True) (n : Nat) (rho sigma : Mat n)",
    ),
    (
        "M05_dephase_with_a_left_inverse",
        "theorem dephase_no_left_inverse : ¬ ∃ s : (Fin 2 → GaussInt) → Mat 2, ∀ rho, s (dephase rho) = rho := by",
        "theorem dephase_no_left_inverse : ∃ s : (Fin 2 → GaussInt) → Mat 2, ∀ rho, s (dephase rho) = rho := by",
    ),
    (
        "M06_hadamard_population_of_ones_is_two_two",
        "theorem adH_ones_population : dephase (adH onesG) = fun j => if j.val = 0 then ⟨4, 0⟩ else gzero := by",
        "theorem adH_ones_population : dephase (adH onesG) = fun _ => ⟨2, 0⟩ := by",
    ),
    (
        "M07_cexp_form_drops_the_weights",
        "    quadRe (cexp rho) v = fsum n (fun j => GaussInt.norm (v j) * (rho j j).re) := by",
        "    quadRe (cexp rho) v = fsum n (fun j => (rho j j).re) := by",
    ),
    (
        "M08_bimodule_with_the_sides_swapped",
        "    cexp (sandwich a b rho) = sandwich a b (cexp rho) := by",
        "    cexp (sandwich a b rho) = sandwich b a (cexp rho) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("lean4/BornObserver/DiagonalRetraction.lean", "DiagonalRetractionMutant.lean")
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 8);
    harness().assert_table_well_formed(TABLE);
}

#[test]
fn originals_compile() {
    harness().assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    harness().assert_mutations_fail_parallel(TABLE);
}
