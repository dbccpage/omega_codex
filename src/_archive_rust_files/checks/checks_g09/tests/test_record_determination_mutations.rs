//! Statement mutations of RecordDetermination that must fail to compile.
//!
//! Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
//! that the statement becomes false. A mutation that still compiles means the theorem did
//! not carry the content it claims. Gated like the other real-Lean mutation tests.
//! The module imports WitnessedDifference.UniversalImageDescent, resolved through LEAN_PATH.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness::new("fm/lean/Math/WitnessedDifference/RecordDetermination.lean", "RecordDeterminationMutant.lean");

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_refinement_wrong_direction",
        "(hs : ∀ x y, s x = s y → r x = r y) {p : X → Prop} {x : X}\n    (h : Determined r p x) : Determined s p x :=\n  fun y hy => h y (hs y x hy)",
        "(hs : ∀ x y, r x = r y → s x = s y) {p : X → Prop} {x : X}\n    (h : Determined r p x) : Determined s p x :=\n  fun y hy => h y (hs y x hy)",
    ),
    (
        "M2_gate_drops_soundness",
        "(gate : O → Prop) (hsound : ∀ x, gate (r x) → safe x) (x : X) :",
        "(gate : O → Prop) (x : X) :",
    ),
    (
        "M3_factivity_on_other_prop",
        "theorem determined_factive {X : Type u} {O : Type v} {r : X → O} {p : X → Prop} {x : X}\n    (h : Determined r p x) : p x :=",
        "theorem determined_factive {X : Type u} {O : Type v} {r : X → O} {p : X → Prop} {x : X}\n    (h : Determined r p x) : ¬ p x :=",
    ),
    (
        "M4_determined_uses_exists",
        "  ∀ y, r y = r x → p y\n",
        "  ∃ y, r y = r x ∧ p y\n",
    ),
    (
        "M5_negative_introspection_drops_hyp",
        "    {p : X → Prop} {x : X} (h : ¬ Determined r p x) :\n    Determined r (fun y => ¬ Determined r p y) x :=",
        "    {p : X → Prop} {x : X} :\n    Determined r (fun y => ¬ Determined r p y) x :=",
    ),
    (
        "M6_fiber_constant_wrong_hyp",
        "(x x' : X) (h : r x = r x') : Determined r p x ↔ Determined r p x' :=",
        "(x x' : X) : Determined r p x ↔ Determined r p x' :=",
    ),
    (
        "M7_and_becomes_or",
        "    Determined r (fun y => p y ∧ q y) x ↔ Determined r p x ∧ Determined r q x :=",
        "    Determined r (fun y => p y ∧ q y) x ↔ Determined r p x ∨ Determined r q x :=",
    ),
    (
        "M8_converse_needs_only_one_prop",
        "    (H : ∀ (p : X → Prop) (x : X), Determined r p x → Determined s p x) :",
        "    (H : ∀ (x : X), Determined r (fun y => r y = r x) x → Determined s (fun _ => True) x) :",
    ),
    (
        "M9_const_record_made_injective",
        "def constRec : Bool → Unit := fun _ => ()",
        "def constRec : Bool → Bool := fun b => b",
    ),
    (
        "M10_isTrue_made_trivial",
        "def isTrue (b : Bool) : Prop := b = true",
        "def isTrue (b : Bool) : Prop := True",
    ),
    (
        "M11_finer_fixture_uses_const",
        "Determined (id : Bool → Bool) isTrue true ∧",
        "Determined constRec isTrue true ∧",
    ),
    (
        "M13_introspection_wrong_record",
        "    Determined r (Determined r p) x :=\n  fun _ hy z hz",
        "    Determined (fun _ => ()) (Determined r p) x :=\n  fun _ hy z hz",
    ),
    (
        "M14_own_record_wrong_prop",
        "    Determined r (fun y => r y = r x) x :=\n  fun _ hy => hy",
        "    Determined r (fun y => y = x) x :=\n  fun _ hy => hy",
    ),
    (
        "M15_greatest_soundness_premise_trivial",
        "      ∀ gate : O → Prop, (∀ x, gate (r x) → safe x) →\n        ∀ y, gate y → allAlong r safe y :=",
        "      ∀ gate : O → Prop, True →\n        ∀ y, gate y → allAlong r safe y :=",
    ),
    (
        "M16_eq_allAlong_replaced_by_p",
        "    (x : X) : Determined r p x = allAlong r p (r x) :=",
        "    (x : X) : Determined r p x = p x :=",
    ),
    (
        "M12_mono_reversed",
        "    (hpq : ∀ y, p y → q y) {x : X} (h : Determined r p x) : Determined r q x :=\n  fun y hy => hpq y (h y hy)",
        "    (hpq : ∀ y, q y → p y) {x : X} (h : Determined r p x) : Determined r q x :=\n  fun y hy => hpq y (h y hy)",
    ),
];

#[test]
fn mutation_anchors_occur_exactly_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}
