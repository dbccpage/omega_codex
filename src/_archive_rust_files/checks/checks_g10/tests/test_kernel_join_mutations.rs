//! Statement mutations of KernelJoin that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WitnessedDifference.ObserverResolution, resolved through LEAN_PATH
//! from the built library.
//!
//! Ported from `tests/test_kernel_join_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/KernelJoin.lean"],
    mutant_file: "KernelJoinMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_finest_drops_second_kernel",
            source: 0,
            old: "def CommonInvariant {Q : Type} (O P R : Observer Q) : Prop :=\n  KernelLe O R ∧ KernelLe P R",
            new: "def CommonInvariant {Q : Type} (O P R : Observer Q) : Prop :=\n  KernelLe O R",
        },
        Mutation {
            label: "M2_join_loses_right_kernel",
            source: 0,
            old: "  | ofRight {x y : Q} : P.map x = P.map y → Join O P x y\n",
            new: "  | ofRight {x y : Q} : O.map x = O.map y → Join O P x y\n",
        },
        Mutation {
            label: "M3_join_loses_transitivity",
            source: 0,
            old: "  | trans {x y z : Q} : Join O P x y → Join O P y z → Join O P x z\n",
            new: "  | trans {x y z : Q} : Join O P x y → Join O P y z → Join O P x y\n",
        },
        Mutation {
            label: "M4_lub_reverse_direction",
            source: 0,
            old: "      (KernelLe O R ∧ KernelLe P R) ↔ KernelLe (joinObserver O P) R := by",
            new: "      (KernelLe O R ∧ KernelLe P R) ↔ KernelLe R (joinObserver O P) := by",
        },
        Mutation {
            label: "M5_nonconstant_iff_total",
            source: 0,
            old: "    ∃ x y : Q, ¬ Join O P x y := by\n  constructor",
            new: "    ∀ x y : Q, ¬ Join O P x y := by\n  constructor",
        },
        Mutation {
            label: "M6_bool_one_sided",
            source: 0,
            old: "(hO : O.map false ≠ O.map true) (hP : P.map false ≠ P.map true) :\n    SameKernel O P",
            new: "(hO : O.map false ≠ O.map true) :\n    SameKernel O P",
        },
        Mutation {
            label: "M7_r3B_becomes_r3A",
            source: 0,
            old: "def r3B : Fin 3 → Bool\n  | 0 => true\n  | 1 => false\n  | 2 => false",
            new: "def r3B : Fin 3 → Bool\n  | 0 => false\n  | 1 => false\n  | 2 => true",
        },
        Mutation {
            label: "M8_misaligned_is_aligned",
            source: 0,
            old: "⟨Fin 2 × Fin 2, fun s => (halfObs.map s, parityObs.map (swap12 s))⟩",
            new: "⟨Fin 2 × Fin 2, fun s => (halfObs.map s, parityObs.map s)⟩",
        },
        Mutation {
            label: "M9_swap_not_a_transposition",
            source: 0,
            old: "def swap12 : Fin 4 → Fin 4\n  | 0 => 0\n  | 1 => 2\n  | 2 => 1\n  | 3 => 3",
            new: "def swap12 : Fin 4 → Fin 4\n  | 0 => 0\n  | 1 => 1\n  | 2 => 2\n  | 3 => 3",
        },
        Mutation {
            label: "M10_identifiable_left_claim_positive",
            source: 0,
            old: "theorem kernel_le_not_identifiable_from_left_alone :\n    ¬ ∃ d",
            new: "theorem kernel_le_not_identifiable_from_left_alone :\n    ∃ d",
        },
        Mutation {
            label: "M11_misaligned_tau_is_identity",
            source: 0,
            old: "          (∀ s, ∃ t, tau t = s) →\n",
            new: "          tau = id →\n",
        },
        Mutation {
            label: "M12_decision_function_wrong_direction",
            source: 0,
            old: "  decide (∀ x y : Fin 3, A x = A y → B x = B y)",
            new: "  decide (∀ x y : Fin 3, B x = B y → A x = A y)",
        },
        Mutation {
            label: "M13_fixture_le_false",
            source: 0,
            old: "theorem r3A_le_r3A : KernelLe (readout r3A) (readout r3A) := by",
            new: "theorem r3A_le_r3A : KernelLe (readout r3A) (readout r3B) := by",
        },
        Mutation {
            label: "M14_aligned_pair_recovers_wrong_side",
            source: 0,
            old: "    KernelLe (pairObserver QB QA) QA :=",
            new: "    KernelLe QA (pairObserver QB QA) :=",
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
