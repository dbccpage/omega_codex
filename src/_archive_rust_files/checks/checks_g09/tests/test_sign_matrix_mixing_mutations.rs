//! Statement mutations of `WitnessedDifference.SignMatrixMixing` (DER-12303) that must fail to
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
        "M01_h4_scale_two",
        "    (h : KeepsH4 u1 u2 u3 u4 p q) (x : P) (hx : 0 < u1 x + u2 x + u3 x + u4 x) : p = 4 * q := by",
        "    (h : KeepsH4 u1 u2 u3 u4 p q) (x : P) (hx : 0 < u1 x + u2 x + u3 x + u4 x) : p = 2 * q := by",
    ),
    (
        "M02_h4_keeps_at_two",
        "theorem h4_keeps (A D C : Int) : KeepsH4 (qf A D C) (qf A D C) (qf A D C) (qf A D C) 4 1 := by",
        "theorem h4_keeps (A D C : Int) : KeepsH4 (qf A D C) (qf A D C) (qf A D C) (qf A D C) 2 1 := by",
    ),
    (
        "M03_h4_row_not_orthogonal",
        "def h4o2 (a1 a2 a3 a4 : P) : P := psub (padd a1 a3) (padd a2 a4)",
        "def h4o2 (a1 a2 a3 a4 : P) : P := psub (padd a1 a2) (padd a3 a4)",
    ),
    (
        "M04_cyclic3_zero_den",
        "theorem cyclic3_only_zero (u1 u2 u3 : P → Int) (p q : Int) (hq : 0 < q)",
        "theorem cyclic3_only_zero (u1 u2 u3 : P → Int) (p q : Int) (hq : 0 ≤ q)",
    ),
    (
        "M05_cyclic4_zero_scale",
        "theorem cyclic4_only_zero (u1 u2 u3 u4 : P → Int) (p q : Int) (hp : 0 < p)",
        "theorem cyclic4_only_zero (u1 u2 u3 u4 : P → Int) (p q : Int) (hp : 0 ≤ p)",
    ),
    (
        "M06_weighted_scale_two",
        "    qf A D C (padd a (padd b b)) + 2 * qf A D C (psub a b) = 3 * (qf A D C a + 2 * qf A D C b) := by",
        "    qf A D C (padd a (padd b b)) + 2 * qf A D C (psub a b) = 2 * (qf A D C a + 2 * qf A D C b) := by",
    ),
];

fn harness() -> Harness {
    Harness {
        timeout: true,
        ..Harness::new("fm/lean/Math/WitnessedDifference/SignMatrixMixing.lean", "SignMatrixMixingMutant.lean")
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
