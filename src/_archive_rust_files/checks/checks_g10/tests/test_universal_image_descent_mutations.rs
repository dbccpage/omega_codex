//! Statement mutations of UniversalImageDescent that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WitnessedDifference.Descent, so LEAN_PATH points at the library build.
//!
//! Ported from `tests/test_universal_image_descent_mutations.py`. `anchors_are_unique` needs no Lean; the two compile
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1` (see `checks_g10::mutations`).

use checks_g10::mutations::{self, Mutation, Suite, Timeout};

static SUITE: Suite = Suite {
    sources: &["fm/lean/Math/WitnessedDifference/UniversalImageDescent.lean"],
    mutant_file: "UniversalImageDescentMutant.lean",
    lake_build: None,
    timeout: Timeout::None,
    mutations: &[
        Mutation {
            label: "M1_allAlong_negated_body",
            source: 0,
            old: "def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=\n  ∀ x, q x = y → A x\n",
            new: "def allAlong {X : Type u} {Y : Type v} (q : X → Y) (A : X → Prop) (y : Y) : Prop :=\n  ∀ x, q x = y → ¬ A x\n",
        },
        Mutation {
            label: "M2_adjunction_reversed_left",
            source: 0,
            old: "    (∀ x, B (q x) → A x) ↔ (∀ y, B y → allAlong q A y) :=\n  ⟨fun h y",
            new: "    (∀ x, A x → B (q x)) ↔ (∀ y, B y → allAlong q A y) :=\n  ⟨fun h y",
        },
        Mutation {
            label: "M3_sound_converse",
            source: 0,
            old: "    (A : X → Prop) (x : X) : allAlong q A (q x) → A x :=\n",
            new: "    (A : X → Prop) (x : X) : A x → allAlong q A (q x) :=\n",
        },
        Mutation {
            label: "M4_greatest_reversed",
            source: 0,
            old: "∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, B y → allAlong q A y :=\n  ⟨allAlong_sound",
            new: "∀ B : Y → Prop, (∀ x, B (q x) → A x) → ∀ y, allAlong q A y → B y :=\n  ⟨allAlong_sound",
        },
        Mutation {
            label: "M5_fiber_constant_conjunction",
            source: 0,
            old: "  ∀ x x', q x = q x' → (A x ↔ A x')\n",
            new: "  ∀ x x', q x = q x' → (A x ∧ A x')\n",
        },
        Mutation {
            label: "M6_and_becomes_or",
            source: 0,
            old: "allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∧ allAlong q B y :=",
            new: "allAlong q (fun x => A x ∧ B x) y ↔ allAlong q A y ∨ allAlong q B y :=",
        },
        Mutation {
            label: "M7_off_image_drops_hypothesis",
            source: 0,
            old: "    (A : X → Prop) (y : Y) (hy : ∀ x, q x ≠ y) : allAlong q A y :=",
            new: "    (A : X → Prop) (y : Y) : allAlong q A y :=",
        },
        Mutation {
            label: "M8_one_point_map_hits_false",
            source: 0,
            old: "def onePoint : Unit → Bool := fun _ => true",
            new: "def onePoint : Unit → Bool := fun _ => false",
        },
        Mutation {
            label: "M9_offimage_fixture_wrong_report",
            source: 0,
            old: "allAlong onePoint (fun _ => False) false ∧\n      ¬ allAlong onePoint (fun _ => False) true",
            new: "allAlong onePoint (fun _ => False) true ∧\n      ¬ allAlong onePoint (fun _ => False) false",
        },
        Mutation {
            label: "M10_disjunction_fixture_both_true",
            source: 0,
            old: "allAlong collapse (fun x => x = true ∨ x = false) () ∧",
            new: "allAlong collapse (fun x => x = true ∨ x = true) () ∧",
        },
        Mutation {
            label: "M11_mixed_fiber_pointwise_a_false",
            source: 0,
            old: "      (fun x : Bool => x = true) true :=",
            new: "      (fun x : Bool => x = true) false :=",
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
