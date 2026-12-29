//! Statement mutations of OccurrenceLadder that must fail to compile.
//!
//! Each mutation weakens, strengthens, or drops one hypothesis of a ladder
//! theorem. A mutation that still compiles means the theorem did not carry the
//! content it claims. Gated like the other real-Lean mutation tests.
//!
//! `mutation_anchors_occur_exactly_once` needs no Lean and always runs; the compiling
//! tests run only with `OMEGA_TEST_LEAN_MUTATIONS=1`.

use checks_g09::lean_mutation::{Harness, Mutation};

const HARNESS: Harness = Harness { prebuild: Some("OccurrenceLadder"), ..Harness::new("fm/lean/Studies/OccurrenceLadder.lean", "OccurrenceLadderMutant.lean") };

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M14_retroactive_not_observable",
        "    ObservableNow srcU dstU\n      (logStep (⟨[()], fun _ => false⟩ : LogState Unit Bool Bool) (.reread id)) false true ∧\n",
        "    ¬ ObservableNow srcU dstU\n      (logStep (⟨[()], fun _ => false⟩ : LogState Unit Bool Bool) (.reread id)) false true ∧\n",
    ),
    (
        "M15_receipt_witnessed_by_later_reread",
        "    ObservableNow srcU dstU s₁.toLog false true ∧ ¬ WitnessedAt srcU dstU s₁ false true := by\n",
        "    ObservableNow srcU dstU s₁.toLog false true ∧ WitnessedAt srcU dstU s₁ false true := by\n",
    ),
    (
        "M16_second_occurrence_decodable",
        "    ¬ ∃ f : (Bool → Bool → Prop) × (Bool → Bool) → Prop,\n      ∀ x : Prop, f ((occModel x).W, (occModel x).Q) = (occModel x).Occurred true := by\n",
        "    ∃ f : (Bool → Bool → Prop) × (Bool → Bool) → Prop,\n      ∀ x : Prop, f ((occModel x).W, (occModel x).Q) = (occModel x).Occurred true := by\n",
    ),
    (
        "M10_iff_weak_rhs",
        "    (∀ e ∈ s.log, s.Q (src e) ≠ s.Q (dst e) → Q' (src e) ≠ Q' (dst e)) := by\n",
        "    (∀ e ∈ s.log, Q' (src e) ≠ Q' (dst e)) := by\n",
    ),
    (
        "M11_guard_to_logStep",
        "    (l : List (LogEvent Ev P R)) : ObservableNow src dst (run (guardedStep src dst) s l) a b := by\n  refine invariant_run (guardedStep src dst) (fun t => ObservableNow src dst t a b) ?_ l s h\n",
        "    (l : List (LogEvent Ev P R)) : ObservableNow src dst (run logStep s l) a b := by\n  refine invariant_run logStep (fun t => ObservableNow src dst t a b) ?_ l s h\n",
    ),
    (
        "M12_W_symm",
        "theorem W_irrefl {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) : Irrefl M.W :=\n",
        "theorem W_irrefl {P : Type u} {R : Type v} (M : EvModel.{u, v, w} P R) : ∀ a b, M.W a b → M.W b a :=\n",
    ),
    (
        "M13_absorbing_exists",
        "    ∀ a b, ¬ ObservableNow srcU dstU (⟨[], id⟩ : LogState Unit Bool Bool) a b := by\n",
        "    ∃ a b, ObservableNow srcU dstU (⟨[], id⟩ : LogState Unit Bool Bool) a b := by\n",
    ),
    (
        "M1_possibly_forall",
        "    Irrefl W ↔ ∃ (O : Type u) (Q : α → O), WitnessedBy W Q := by\n",
        "    Irrefl W ↔ ∀ (O : Type u) (Q : α → O), WitnessedBy W Q := by\n",
    ),
    (
        "M2_isApart_no_hdec",
        "    (hdec : ∀ x z : α, Apart Q x z ∨ ¬ Apart Q x z) : IsApart (Apart Q) where\n",
        "    : IsApart (Apart Q) where\n",
    ),
    (
        "M3_wem_to_lem",
        "    IsApart (Apart (id : Prop → Prop)) ↔ ∀ p : Prop, ¬ p ∨ ¬ ¬ p :=\n",
        "    IsApart (Apart (id : Prop → Prop)) ↔ ∀ p : Prop, p ∨ ¬ p :=\n",
    ),
    (
        "M4_possible_witnessed",
        "    ¬ possible.W false true :=\n",
        "    possible.W false true :=\n",
    ),
    (
        "M5_mult_one_two_events",
        "    ∃ e e' : twoEvents.Event, e ≠ e' ∧ twoEvents.Occurred e ∧ twoEvents.Occurred e' :=\n",
        "    ∃ e e' : oneEvent.Event, e ≠ e' ∧ oneEvent.Occurred e ∧ oneEvent.Occurred e' :=\n",
    ),
    (
        "M6_orientation_symm",
        "    oneEvent.W false true ∧ ¬ oneEvent.W true false ∧\n",
        "    oneEvent.W false true ∧ oneEvent.W true false ∧\n",
    ),
    (
        "M7_decodable",
        "    ¬ ∃ f : (Bool → Bool → Prop) × (Bool → Unit) → Prop,\n",
        "    ∃ f : (Bool → Bool → Prop) × (Bool → Unit) → Prop,\n",
    ),
    (
        "M8_readout_only_no_hyp",
        "    (l : List (LogEvent Ev P R)) (hl : ∀ e ∈ l, e.isReadout) (s : LogState Ev P R) :\n",
        "    (l : List (LogEvent Ev P R)) (s : LogState Ev P R) :\n",
    ),
    (
        "M9_witness_kept",
        "    ¬ ObservableNow srcU dstU (logStep separatedState (.reread fun _ => false)) false true := by\n",
        "    ObservableNow srcU dstU (logStep separatedState (.reread fun _ => false)) false true := by\n",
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
