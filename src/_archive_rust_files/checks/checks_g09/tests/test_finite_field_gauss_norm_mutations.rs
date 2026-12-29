//! Statement mutations of `PhaseKernels.FiniteFieldGaussNorm` that must fail to compile.
//!
//! Each row weakens a term or falsifies a headline statement: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and `LEAN_PATH` at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_drop_a_nonzero_in_quad_gauss_norm",
        "    {a : Fin q} (ha : a ≠ F.zero) (b : Fin q) :\n    normSq S (quadGaussSum F S ψ a b) = natMul S.toScalars q := by",
        "    {a : Fin q} (b : Fin q) :\n    normSq S (quadGaussSum F S ψ a b) = natMul S.toScalars q := by",
    ),
    (
        "M02_drop_two_ne_zero_in_finfield",
        "  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one\n  two_ne_zero : add one one ≠ zero",
        "  mul_inv_cancel : ∀ a, a ≠ zero → mul a (inv a) = one",
    ),
    (
        "M03_wrong_gauss_norm_q_plus_one",
        "    normSq S (quadGaussSum F S ψ a b) = natMul S.toScalars q := by",
        "    normSq S (quadGaussSum F S ψ a b) = natMul S.toScalars (q + 1) := by",
    ),
    (
        "M04_drop_distinct_bases_in_mub_chirp_chirp",
        "    {a a' : Fin q} (haa' : a ≠ a') (b b' : Fin q) :\n    normSq S (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b')) = natMul S.toScalars q ∧",
        "    {a a' : Fin q} (b b' : Fin q) :\n    normSq S (inner S (chirpVec F S ψ a b) (chirpVec F S ψ a' b')) = natMul S.toScalars q ∧",
    ),
    (
        "M05_wrong_degenerate_radical_norm_9",
        "theorem z9_degenerate_radical_norm_27 :\n    normSq eisensteinStar (sumFin eisensteinStar.toScalars z9DegF) =\n      natMul eisensteinStar.toScalars 27 := by",
        "theorem z9_degenerate_radical_norm_27 :\n    normSq eisensteinStar (sumFin eisensteinStar.toScalars z9DegF) =\n      natMul eisensteinStar.toScalars 9 := by",
    ),
    (
        "M06_drop_invQ_in_chirp_basis_expansion",
        "    (invQ : R) (hinvQ : S.mul invQ (natMul S.toScalars q) = S.one)\n    (a : Fin q) (v : Fin q → R) (x : Fin q) :\n    sumFin S.toScalars (fun b =>\n      S.mul (S.mul invQ (inner S v (chirpVec F S ψ a b))) (chirpVec F S ψ a b x)) = v x := by",
        "    (invQ : R)\n    (a : Fin q) (v : Fin q → R) (x : Fin q) :\n    sumFin S.toScalars (fun b =>\n      S.mul (S.mul invQ (inner S v (chirpVec F S ψ a b))) (chirpVec F S ψ a b x)) = v x := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/PhaseKernels/FiniteFieldGaussNorm.lean",
            "FiniteFieldGaussNormMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 6);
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
