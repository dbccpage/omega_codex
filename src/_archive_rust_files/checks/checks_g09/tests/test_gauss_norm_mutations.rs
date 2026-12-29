//! Statement mutations of `PhaseKernels.GaussNorm` (DER-11501) that must fail to compile.
//!
//! Each row makes a definition, a term or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_alpha_divisible_by_p",
        "(h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) (hα : ¬ (p : Int) ∣ α) :",
        "(h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) :",
    ),
    (
        "M02_norm_one_more",
        "      = sumTo S (fun _ => S.one) p := by\n  have hp := hord.pos",
        "      = sumTo S (fun _ => S.one) (p + 1) := by\n  have hp := hord.pos",
    ),
    (
        "M03_square_not_norm",
        "          (sumTo S (fun y : Nat => zp S p z (-(cost α β γ (y : Int)))) p)\n      = sumTo S (fun _ => S.one) p := by\n  have hp",
        "          (sumTo S (fun y : Nat => zp S p z (cost α β γ (y : Int))) p)\n      = sumTo S (fun _ => S.one) p := by\n  have hp",
    ),
    (
        "M04_fixture_value",
        "(-(cost 1 1 0 (y : Int)))) 3) = 3 := by decide",
        "(-(cost 1 1 0 (y : Int)))) 3) = 4 := by decide",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/GaussNorm.lean", "GaussNormMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 4);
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
