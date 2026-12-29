//! Statement mutations of `PhaseKernels.QuadraticMassKeeping` (DER-11500) that must fail to compile.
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
        "(h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) (hα : ¬ (p : Int) ∣ α) (y y' : Int)",
        "(h2 : ¬ (p : Int) ∣ 2) (α β γ : Int) (y y' : Int)",
    ),
    (
        "M02_rows_need_not_differ",
        "    (hy : ¬ (p : Int) ∣ (y - y')) :\n",
        "    :\n",
    ),
    (
        "M03_diagonal_one_more",
        "cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y))) p\n      = sumTo S (fun _ => S.one) p := by",
        "cost α β γ ((x : Int) - y) - cost α β γ ((x : Int) - y))) p\n      = sumTo S (fun _ => S.one) (p + 1) := by",
    ),
    (
        "M04_plane_wave_sign",
        "          (zp S p z (k * y - w * k * k)) := by",
        "          (zp S p z (k * y + w * k * k)) := by",
    ),
    (
        "M05_inverse_of_2a_not_4a",
        "(hw : (p : Int) ∣ (4 * a * w - 1))",
        "(hw : (p : Int) ∣ (2 * a * w - 1))",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/PhaseKernels/QuadraticMassKeeping.lean", "QuadraticMassKeepingMutant.lean") }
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
