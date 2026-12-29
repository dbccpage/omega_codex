//! Statement mutations of `PhaseKernels.CayleyStep` (DER-11507) that must fail to compile.
//!
//! Each row makes a headline statement, a term or a fixture value false: label, text to
//! replace, replacement. A mutant that still compiles means the theorem did not carry the
//! content claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_euler_defect_sign_flipped",
        "      = S.add S.one (S.mul h h) := by",
        "      = S.add S.one (S.neg (S.mul h h)) := by",
    ),
    (
        "M02_cayley_for_anti_self_adjoint",
        "theorem cayley_unitary (h binv : A) (hh : S.star h = h)",
        "theorem cayley_unitary (h binv : A) (hh : S.star h = S.neg h)",
    ),
    (
        "M03_conserves_negated",
        "(S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))) = h := by",
        "(S.mul binv (S.add S.one (S.neg (S.mul S.iu h)))) = S.neg h := by",
    ),
    (
        "M04_smatrix_identity_plus",
        "    (two : ∀ u v : A, S.add u u = S.add v v → u = v) :\n    S.add T (S.neg (S.star T)) = S.mul (S.add S.iu S.iu) (S.mul (S.star T) T) := by\n  have",
        "    (two : ∀ u v : A, S.add u u = S.add v v → u = v) :\n    S.add T (S.star T) = S.mul (S.add S.iu S.iu) (S.mul (S.star T) T) := by\n  have",
    ),
    (
        "M05_flip_weight_swapped",
        "V.c.normSq = 16 ∧ V.a.normSq = 9",
        "V.c.normSq = 9 ∧ V.a.normSq = 16",
    ),
    (
        "M06_euler_fixture_unitary",
        "W.star.mul W = M.scalar 125 ∧",
        "W.star.mul W = M.scalar 25 ∧",
    ),
    (
        "M07_f9_euler_keeps_mass",
        "(add one (neg (mul iu one))) = ⟨2, 0⟩ := by decide",
        "(add one (neg (mul iu one))) = one := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("lean4/PhaseKernels/CayleyStep.lean", "CayleyStepMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 7);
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
