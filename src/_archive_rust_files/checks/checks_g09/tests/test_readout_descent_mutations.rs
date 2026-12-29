//! Statement mutations of `OmegaCodex.ReadoutDescent` (DER-12200, DER-12202) that must fail to compile.
//!
//! Each row makes a definition or a headline statement false: label, text to replace,
//! replacement. A mutant that still compiles means the theorem did not carry the content
//! claimed for it.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling tests run
//! only with `OMEGA_TEST_LEAN_MUTATIONS=1` and LEAN_PATH at the library build.

use checks_g09::lean_mutation::{Harness, Mutation};

/// label, text to replace, replacement
const TABLE: &[Mutation] = &[
    (
        "M01_descent_iff_reversed_divisibility",
        "    Descends (modRead N m) (modRead N d) ↔ d ∣ m := by",
        "    Descends (modRead N m) (modRead N d) ↔ m ∣ d := by",
    ),
    (
        "M02_general_iff_without_the_injective_case",
        "    Descends (modRead N m) (modRead N d) ↔ d ∣ m ∨ N ≤ m := by",
        "    Descends (modRead N m) (modRead N d) ↔ d ∣ m ∨ N < m := by",
    ),
    (
        "M03_compression_exists_iff_reversed",
        "    (hd : d ∣ N) : Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ d ∣ m := by",
        "    (hd : d ∣ N) : Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ m ∣ d := by",
    ),
    (
        "M04_no_compression_without_m_below_N",
        "theorem no_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hmN : m < N)",
        "theorem no_compression (N m d : Nat) (hN : 0 < N) (hm0 : 0 < m) (hmN : m ≤ N)",
    ),
    (
        "M05_refuting_pair_without_m_below_N",
        "theorem mod_not_descends (N m d : Nat) (hmN : m < N) (h : ¬ d ∣ m) :",
        "theorem mod_not_descends (N m d : Nat) (hmN : m ≤ N) (h : ¬ d ∣ m) :",
    ),
    (
        "M06_control_three_divides_four",
        "    Descends (modRead 4 4) (modRead 4 3) ∧ ¬ (3 ∣ 4) := by",
        "    Descends (modRead 4 4) (modRead 4 3) ∧ (3 ∣ 4) := by",
    ),
    (
        "M07_fixture_mod_three_descends_along_mod_four",
        "    ¬ Descends (modRead 12 4) (modRead 12 3) :=",
        "    Descends (modRead 12 4) (modRead 12 3) :=",
    ),
    (
        "M08_run_adds_one_too_many",
        "    (run (cyc N d hN) (List.replicate k ()) x).val = (x.val + k) % N := by",
        "    (run (cyc N d hN) (List.replicate k ()) x).val = (x.val + k + 1) % N := by",
    ),
    (
        "M09_factor_without_the_section",
        "    (hs : ∀ a, q (s a) = a) (h : Descends q r) : ∀ x, r x = r (s (q x)) := by",
        "    (h : Descends q r) : ∀ x, r x = r (s (q x)) := by",
    ),
    (
        "M10_compression_forces_the_wrong_divisibility",
        "    (f : Compression (cyc N d hN) (cyc m d hm0)) : m ∣ N := by",
        "    (f : Compression (cyc N d hN) (cyc m d hm0)) : N ∣ m := by",
    ),
    (
        "M11_existence_iff_without_the_identity",
        "    Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ m ∣ N ∧ (d ∣ m ∨ m = N) := by",
        "    Nonempty (Compression (cyc N d hN) (cyc m d hm0)) ↔ m ∣ N ∧ d ∣ m := by",
    ),
    (
        "M12_fixture_six_to_four_has_a_compression",
        "    ¬ Nonempty (Compression (cyc 6 d (by decide)) (cyc 4 d (by decide))) := by",
        "    Nonempty (Compression (cyc 6 d (by decide)) (cyc 4 d (by decide))) := by",
    ),
    (
        "M13_identity_fixture_claims_three_divides_four",
        "    Nonempty (Compression (cyc 4 3 (by decide)) (cyc 4 3 (by decide))) ∧ ¬ (3 ∣ 4) :=",
        "    Nonempty (Compression (cyc 4 3 (by decide)) (cyc 4 3 (by decide))) ∧ (3 ∣ 4) :=",
    ),
];

fn harness() -> Harness {
    Harness { timeout: true, ..Harness::new("fm/lean/Math/OmegaCodex/ReadoutDescent.lean", "ReadoutDescentMutant.lean") }
}

#[test]
fn mutation_anchors_occur_exactly_once() {
    assert_eq!(TABLE.len(), 13);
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
