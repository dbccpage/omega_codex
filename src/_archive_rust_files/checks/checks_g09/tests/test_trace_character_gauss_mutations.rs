//! Statement mutations of `PhaseKernels.TraceCharacterGauss` that must fail to compile.
//!
//! Each row weakens a term or falsifies a headline statement: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.

use checks_g09::lean_mutation::{Harness, Mutation};

const TABLE: &[Mutation] = &[
    (
        "M01_wrong_fiber_partition_in_trace_ker_mul_prime_eq_card",
        "    p * (traceFiber T ⟨0, T.hp⟩).length = q := by",
        "    (traceFiber T ⟨0, T.hp⟩).length = q := by",
    ),
    (
        "M02_wrong_exponent_in_trace_fiber_uniform_prime_pow",
        "    (h2 : ¬ (p : Int) ∣ 2) (hq : q = p ^ k) (hk : 1 ≤ k) (c : Fin p) :\n    (traceFiber T c).length = p ^ (k - 1) := by",
        "    (h2 : ¬ (p : Int) ∣ 2) (hq : q = p ^ k) (hk : 1 ≤ k) (c : Fin p) :\n    (traceFiber T c).length = p ^ k := by",
    ),
    (
        "M03_swap_branches_in_trace_linear_char_sum_dichotomy",
        "    sumFin S.toScalars (fun x => (traceStarAddChar F T S z hord hstar).val (F.mul b x)) =\n      if b = F.zero then PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q else S.zero := by",
        "    sumFin S.toScalars (fun x => (traceStarAddChar F T S z hord hstar).val (F.mul b x)) =\n      if b = F.zero then S.zero else PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q := by",
    ),
    (
        "M04_drop_nonzero_term_in_trace_quad_gauss_norm_sq",
        "    (hstar : S.star z = zp S.toScalars p z (-1))\n    {a : Fin q} (ha : a ≠ F.zero) (b : Fin q) :\n    normSq S (quadGaussSum F S (traceStarAddChar F T S z hord hstar) a b) =\n      PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q :=",
        "    (hstar : S.star z = zp S.toScalars p z (-1))\n    {a : Fin q} (b : Fin q) :\n    normSq S (quadGaussSum F S (traceStarAddChar F T S z hord hstar) a b) =\n      PhaseKernels.FiniteFieldGaussNorm.natMul S.toScalars q :=",
    ),
    (
        "M05_wrong_fiber_size_in_gf27_fixture",
        "theorem gf27_trace_fibers_eq_9 (c : Fin 3) :\n    (traceFiber gf27Trace c).length = 9 :=",
        "theorem gf27_trace_fibers_eq_9 (c : Fin 3) :\n    (traceFiber gf27Trace c).length = 3 :=",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new(
            "fm/lean/Math/PhaseKernels/TraceCharacterGauss.lean",
            "TraceCharacterGaussMutant.lean",
        )
    }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 5);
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
