//! Statement mutations of BinaryCoding that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement or a fixture so that the statement
//! becomes false. A mutation that still compiles means the theorem did not carry the content it
//! claims. Gated like the other real-Lean mutation tests; LEAN_PATH points at the library build
//! (the module imports ProfilePreorderAndGenerator).
//!
//! Ported from `tests/test_binary_coding_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["lean4/Computation/BinaryCoding.lean"],
    mutant_file: "BinaryCodingMutant.lean",
    lake_build: None,
    timeout: Timeout::Env { var: "OMEGA_MUTATION_TIMEOUT", default: 600 },
    mutations: &[
        Mutation {
            label: "M1_width_floor_strict",
            source: 0,
            old: "      (∀ i < N, ∀ j < N, c i = c j → i = j)) ↔ N ≤ 2 ^ w :=",
            new: "      (∀ i < N, ∀ j < N, c i = c j → i = j)) ↔ N < 2 ^ w :=",
        },
        Mutation {
            label: "M2_floor_one_less",
            source: 0,
            old: "    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) : N ≤ 2 ^ w := by",
            new: "    (hinj : ∀ i < N, ∀ j < N, c i = c j → i = j) : N ≤ 2 ^ w - 1 := by",
        },
        Mutation {
            label: "M3_exact_width_pow_smaller_works",
            source: 0,
            old: "    (1 ≤ k → ¬ ∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k - 1) ∧",
            new: "    (1 ≤ k → ¬ ∃ c : Nat → List Bool, (∀ i < 2 ^ k, (c i).length = k) ∧",
        },
        Mutation {
            label: "M4_bits_roundtrip_no_mod",
            source: 0,
            old: "theorem ofBits_toBits (k n : Nat) : ofBits (toBits k n) = n % 2 ^ k := by",
            new: "theorem ofBits_toBits (k n : Nat) : ofBits (toBits k n) = n := by",
        },
        Mutation {
            label: "M5_ofBits_bound_off",
            source: 0,
            old: "theorem ofBits_lt (l : List Bool) : ofBits l < 2 ^ l.length := by",
            new: "theorem ofBits_lt (l : List Bool) : ofBits l + 1 < 2 ^ l.length := by",
        },
        Mutation {
            label: "M6_encWord_length_wrong",
            source: 0,
            old: "(encWord w idx word).length = w * word.length := by",
            new: "(encWord w idx word).length = w + word.length := by",
        },
        Mutation {
            label: "M7_decoder_drops_width_hyp",
            source: 0,
            old: "theorem decWord_encWord (hw : 1 ≤ w) (hdec",
            new: "theorem decWord_encWord (hdec",
        },
        Mutation {
            label: "M8_width_zero_injective",
            source: 0,
            old: "    ¬ (∀ u v : List α, encWord 0 idx u = encWord 0 idx v → u = v) := by",
            new: "    (∀ u v : List α, encWord 0 idx u = encWord 0 idx v → u = v) := by",
        },
        Mutation {
            label: "M9_toBits_length_off",
            source: 0,
            old: "theorem toBits_length (k n : Nat) : (toBits k n).length = k := by",
            new: "theorem toBits_length (k n : Nat) : (toBits k n).length = k + 1 := by",
        },
        Mutation {
            label: "M7_decoder_width_zero_allowed",
            source: 0,
            old: "theorem decWord_encWord (hw : 1 ≤ w) (hdec",
            new: "theorem decWord_encWord (hw : 0 ≤ w) (hdec",
        },
        Mutation {
            label: "M10_marks_relabel_not_injective",
            source: 0,
            old: "    {u v : List α} (h : (encWord w idx u).map e = (encWord w idx v).map e) : u = v := by",
            new: "    {u v : List α} (h : (encWord w idx u).map e = (encWord w idx v).map e) : u ≠ v := by",
        },
    ],
};

#[test]
fn anchors_are_unique() {
    mutations::assert_anchors(&SUITE);
}

#[test]
fn original_compiles() {
    mutations::assert_originals_compile(&SUITE);
}

#[test]
fn mutations_fail_to_compile() {
    mutations::assert_mutations_fail(&SUITE);
}
