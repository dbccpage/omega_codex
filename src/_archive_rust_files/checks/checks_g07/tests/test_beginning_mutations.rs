//! Statement mutations of Beginning that must fail to compile.
//!
//! Each mutation changes a definition or a theorem statement so that a statement of the
//! module becomes false. A mutation that still compiles means the theorem did not carry the
//! content it claims. The unmutated source is compiled first as a control: without it a broken
//! build would reject every mutant. The module imports PointingFloor, so the library build
//! must exist under .lake/build/lib/lean.
//!
//! Two kinds of evidence. A nonzero return code shows only that the mutant does not compile,
//! not why: a mutant that drops a hypothesis also breaks the proof that uses it. So every
//! mutant also has a WITNESSES entry. The test appends to the mutant one `example : False`
//! that applies a mutated theorem itself to a concrete counterexample (one occurrence between
//! the two Booleans, the one-point place sort, the looping step on one state). The mutated
//! theorem enters the environment even though its proof fails, so the example type-checks
//! only if the mutated statement elaborates as written and the named instance refutes it. The
//! test then requires every error of the mutant to lie before the appended block, and rejects
//! a witness that is or uses a placeholder.
//!
//! COVERS names, for every mutant, the theorem whose mutated statement the witness refutes.
//! Every theorem of the module is covered by at least one mutant.
//!
//! Variants that are deliberately absent:
//! - `GlueKer` replaced by equality of ends, and `oneOcc` pointed from the target end to the
//!   source end: the definitions that use them no longer elaborate, so no later statement is
//!   left to refute;
//! - `oneOcc_initial` stated of `twoOcc`: the object is defined after the theorem. M20 gives
//!   the one-occurrence object both edges instead, and M27 states initiality of `twoOcc`;
//! - `collapse` replaced by an injective map: there is none into `Unit`;
//! - the second half of `bill_leaves_open` stated of an initial object: M40 covers the first
//!   half, and the second would need the carrier statement of PointedInitiality unpacked.
//!
//! The five table tests need no Lean and always run. The four compiling tests run only with
//! `OMEGA_TEST_LEAN_MUTATIONS=1`; otherwise each prints a line beginning `skipped` and passes.
//! The tables were converted mechanically from the former tests/test_beginning_mutations.py.

use checks_g07::lean_mutation::{has_word, located};
use checks_g09::lean_mutation::{gate_on, Harness, Mutation};
use std::collections::BTreeSet;

const HARNESS: Harness = Harness::new("fm/lean/WitnessedDifference/Beginning.lean", "BeginningMutant.lean");
const MUTANT_FILE: &str = "BeginningMutant.lean";

/// label, text to replace, replacement
const MUTATIONS: &[Mutation] = &[
    (
        "M1_ends_are_sources_only",
        r#"def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v
"#,
        r#"def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v
"#,
    ),
    (
        "M2_supported_when_some_place_is_an_end",
        r#"def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v
"#,
        r#"def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∃ v, IsEnd s t v
"#,
    ),
    (
        "M3_ends_without_a_related_pair",
        r#"theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} (h : qRel s t x y) :
"#,
        r#"theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} :
"#,
    ),
    (
        "M4_every_place_is_unrelated",
        r#"theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} (h : ¬ IsEnd s t v) :
"#,
        r#"theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} :
"#,
    ),
    (
        "M5_ends_are_the_image_of_the_source_map",
        r#"    IsEnd s t v ↔ ∃ p, glue s t p = v := by
"#,
        r#"    IsEnd s t v ↔ ∃ o, s o = v := by
"#,
    ),
    (
        "M6_supported_iff_sources_reach_every_place",
        r#"    Supported s t ↔ ∀ v, ∃ p, glue s t p = v :=
"#,
        r#"    Supported s t ↔ ∀ v, ∃ o, s o = v :=
"#,
    ),
    (
        "M7_all_classes_of_ends_are_one",
        r#"    ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w := by
"#,
        r#"    ∀ u w : Quot (GlueKer s t), u = w := by
"#,
    ),
    (
        "M8_classes_reach_every_place_iff_sources_do",
        r#"    (∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t := by
"#,
        r#"    (∀ v, ∃ u, ofEnds s t u = v) ↔ ∀ v, ∃ o, s o = v := by
"#,
    ),
    (
        "M9_support_never_fails",
        r#"    ¬ Supported (fun _ : Unit => some false) (fun _ : Unit => some true) := by
"#,
        r#"    Supported (fun _ : Unit => some false) (fun _ : Unit => some true) := by
"#,
    ),
    (
        "M10_rehousing_along_any_map_keeps_the_relation",
        r#"    (hj : ∀ x y, j x = j y → x = y) (x y : V) :
"#,
        r#"    (x y : V) :
"#,
    ),
    (
        "M11_every_place_is_outside",
        r#"    (h : ∀ x, j x ≠ v') : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v' := by
"#,
        r#"    : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v' := by
"#,
    ),
    (
        "M12_rehousing_along_any_map_keeps_irreflexivity",
        r#"theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) :
"#,
        r#"theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V') :
"#,
    ),
    (
        "M13_a_loop_without_merging",
        r#"theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc)
    (h : j (s o) = j (t o)) :
"#,
        r#"theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc) :
"#,
    ),
    (
        "M14_collapse_keeps_irreflexivity",
        r#"      ¬ Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=
"#,
        r#"      Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=
"#,
    ),
    (
        "M15_support_after_any_map",
        r#"theorem rehouse_supported_iff {Oc V V' : Type} (s t : Oc → V) (j : V → V')
    (hj : ∀ x y, j x = j y → x = y) :
"#,
        r#"theorem rehouse_supported_iff {Oc V V' : Type} (s t : Oc → V) (j : V → V') :
"#,
    ),
    (
        "M16_support_after_a_map_that_misses_a_place",
        r#"      Supported s t ∧ ∀ v', ∃ x, j x = v' := by
"#,
        r#"      Supported s t := by
"#,
    ),
    (
        "M17_gluing_with_the_ends_exchanged_is_the_identity",
        r#"theorem own_ends_glue_id {Oc : Type} (p : Oc × Bool) : glue (endS (Oc := Oc)) endT p = p := by
"#,
        r#"theorem own_ends_glue_id {Oc : Type} (p : Oc × Bool) : glue (endT (Oc := Oc)) endS p = p := by
"#,
    ),
    (
        "M18_supported_by_source_ends_alone",
        r#"theorem own_ends_supported (Oc : Type) : Supported (endS (Oc := Oc)) endT :=
"#,
        r#"theorem own_ends_supported (Oc : Type) : Supported (endS (Oc := Oc)) endS :=
"#,
    ),
    (
        "M19_unglued_ends_related_both_ways",
        r#"    ∀ x y, qRel (endS (Oc := Oc)) endT x y → ¬ qRel (endS (Oc := Oc)) endT y x := by
"#,
        r#"    ∀ x y, qRel (endS (Oc := Oc)) endT x y → qRel (endS (Oc := Oc)) endT y x := by
"#,
    ),
    (
        "M20_one_occurrence_with_both_edges",
        r#"def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩
"#,
        r#"def oneOcc : PtdRel := ⟨Unit × Bool, fun x y => qRel endS endT x y ∨ qRel endS endT y x, endS (), endT (), Or.inl (quiver_token endS endT ())⟩
"#,
    ),
    (
        "M21_designated_points_equal",
        r#"theorem oneOcc_ne : oneOcc.a ≠ oneOcc.b := initial_a_ne_b oneOcc_initial
"#,
        r#"theorem oneOcc_ne : oneOcc.a = oneOcc.b := initial_a_ne_b oneOcc_initial
"#,
    ),
    (
        "M22_the_edge_runs_backwards",
        r#"theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.a ∧ y = oneOcc.b :=
"#,
        r#"theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.b ∧ y = oneOcc.a :=
"#,
    ),
    (
        "M23_isomorphic_to_the_both_ways_pair",
        r#"    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by
"#,
        r#"    ∃ (f : Hom oneOcc s2) (g : Hom s2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH s2 := by
"#,
    ),
    (
        "M24_the_two_morphisms_agree",
        r#"theorem twoOccA_ne_twoOccB : twoOccA ≠ twoOccB := by
"#,
        r#"theorem twoOccA_ne_twoOccB : twoOccA = twoOccB := by
"#,
    ),
    (
        "M25_two_occurrences_are_initial",
        r#"theorem twoOcc_not_initial : ¬ Initial twoOcc := by
"#,
        r#"theorem twoOcc_not_initial : Initial twoOcc := by
"#,
    ),
    (
        "M26_forced_read_backwards",
        r#"def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m
"#,
        r#"def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, fact m → bill m
"#,
    ),
    (
        "M27_countermodel_outside_the_bill",
        r#"theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M) (hm : bill m)
"#,
        r#"theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M)
"#,
    ),
    (
        "M28_countermodel_in_which_the_fact_holds",
        r#"    (hf : ¬ fact m) : ¬ Forced bill fact := fun h => hf (h m hm)
"#,
        r#"    : ¬ Forced bill fact := fun h => hf (h m hm)
"#,
    ),
    (
        "M29_bill_without_irreflexivity",
        r#"def beginningBill (P : PtdRel) : Prop := Irrefl P.r
"#,
        r#"def beginningBill (P : PtdRel) : Prop := True
"#,
    ),
    (
        "M30_third_place_differs_from_one_point_only",
        r#"def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∧ x ≠ P.b
"#,
        r#"def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∨ x ≠ P.b
"#,
    ),
    (
        "M31_second_edge_is_any_edge",
        r#"def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)
"#,
        r#"def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y
"#,
    ),
    (
        "M32_one_occurrence_is_not_a_model",
        r#"theorem oneOcc_bill : beginningBill oneOcc :=
"#,
        r#"theorem oneOcc_bill : ¬ beginningBill oneOcc :=
"#,
    ),
    (
        "M33_one_occurrence_has_a_third_place",
        r#"theorem oneOcc_no_third : ¬ HasThird oneOcc := by
"#,
        r#"theorem oneOcc_no_third : HasThird oneOcc := by
"#,
    ),
    (
        "M34_one_occurrence_has_a_second_edge",
        r#"theorem oneOcc_no_second_edge : ¬ HasSecondEdge oneOcc := by
"#,
        r#"theorem oneOcc_no_second_edge : HasSecondEdge oneOcc := by
"#,
    ),
    (
        "M35_a_third_place_is_forced",
        r#"theorem third_not_forced : ¬ Forced beginningBill HasThird :=
"#,
        r#"theorem third_not_forced : Forced beginningBill HasThird :=
"#,
    ),
    (
        "M36_a_second_edge_is_forced",
        r#"theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge :=
"#,
        r#"theorem second_edge_not_forced : Forced beginningBill HasSecondEdge :=
"#,
    ),
    (
        "M37_an_initial_object_with_a_second_edge",
        r#"    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) := by
"#,
        r#"    (∃ P, Initial P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) := by
"#,
    ),
    (
        "M38_the_bill_forces_equal_points",
        r#"theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=
"#,
        r#"theorem ne_forced : Forced beginningBill (fun P => P.a = P.b) :=
"#,
    ),
    (
        "M39_embeds_without_the_bill",
        r#"theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :
"#,
        r#"theorem beginning_embeds (T : PtdRel) (h : Hom oneOcc T) :
"#,
    ),
    (
        "M40_one_way_from_a_count_that_is_not_lowered",
        r#"    (hmu : ∀ x y, step x y → mu x < mu y) :
"#,
        r#"    (hmu : ∀ x y, step x y → mu x ≤ mu y) :
"#,
    ),
    (
        "M41_step_carries_the_bill_without_strict_rise",
        r#"    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :
"#,
        r#"    (hmu : ∀ x y, step x y → mu x ≤ mu y) (s s' : S) (h : step s s') :
"#,
    ),
    (
        "M42_add_one_read_backwards",
        r#"def succStep : Nat → Nat → Prop := fun x y => y = x + 1
"#,
        r#"def succStep : Nat → Nat → Prop := fun x y => x = y + 1
"#,
    ),
    (
        "M43_add_one_lowers",
        r#"theorem succ_step_raises : ∀ x y : Nat, succStep x y → x < y :=
"#,
        r#"theorem succ_step_raises : ∀ x y : Nat, succStep x y → y < x :=
"#,
    ),
    (
        "M44_looping_step_without_a_loop",
        r#"def loopStep : Unit → Unit → Prop := fun _ _ => True
"#,
        r#"def loopStep : Unit → Unit → Prop := fun _ _ => False
"#,
    ),
    (
        "M45_looping_step_strictly_raises",
        r#"    (∀ x y : Unit, loopStep x y → (fun _ : Unit => 0) x ≤ (fun _ : Unit => 0) y) ∧
"#,
        r#"    (∀ x y : Unit, loopStep x y → (fun _ : Unit => 0) x < (fun _ : Unit => 0) y) ∧
"#,
    ),
];

/// The theorem whose mutated statement each witness refutes.
const COVERS: &[(&str, &str)] = &[
    ("M1_ends_are_sources_only", "related_are_ends"),
    ("M2_supported_when_some_place_is_an_end", "support_can_fail"),
    ("M3_ends_without_a_related_pair", "related_are_ends"),
    ("M4_every_place_is_unrelated", "unoccupied_unrelated"),
    ("M5_ends_are_the_image_of_the_source_map", "isEnd_iff_glue"),
    ("M6_supported_iff_sources_reach_every_place", "supported_iff_glue_onto"),
    ("M7_all_classes_of_ends_are_one", "ofEnds_injective"),
    ("M8_classes_reach_every_place_iff_sources_do", "ofEnds_onto_iff_supported"),
    ("M9_support_never_fails", "support_can_fail"),
    ("M10_rehousing_along_any_map_keeps_the_relation", "rehouse_rel"),
    ("M11_every_place_is_outside", "rehouse_outside"),
    ("M12_rehousing_along_any_map_keeps_irreflexivity", "rehouse_irrefl"),
    ("M13_a_loop_without_merging", "merge_makes_loop"),
    ("M14_collapse_keeps_irreflexivity", "collapse_not_rehousing"),
    ("M15_support_after_any_map", "rehouse_supported_iff"),
    ("M16_support_after_a_map_that_misses_a_place", "rehouse_supported_iff"),
    ("M17_gluing_with_the_ends_exchanged_is_the_identity", "own_ends_glue_id"),
    ("M18_supported_by_source_ends_alone", "own_ends_supported"),
    ("M19_unglued_ends_related_both_ways", "own_ends_asymm"),
    ("M20_one_occurrence_with_both_edges", "oneOcc_initial"),
    ("M21_designated_points_equal", "oneOcc_ne"),
    ("M22_the_edge_runs_backwards", "oneOcc_edge_iff"),
    ("M23_isomorphic_to_the_both_ways_pair", "oneOcc_iso_d2"),
    ("M24_the_two_morphisms_agree", "twoOccA_ne_twoOccB"),
    ("M25_two_occurrences_are_initial", "twoOcc_not_initial"),
    ("M26_forced_read_backwards", "ne_forced"),
    ("M27_countermodel_outside_the_bill", "not_forced_of_model"),
    ("M28_countermodel_in_which_the_fact_holds", "not_forced_of_model"),
    ("M29_bill_without_irreflexivity", "ne_forced"),
    ("M30_third_place_differs_from_one_point_only", "oneOcc_no_third"),
    ("M31_second_edge_is_any_edge", "oneOcc_no_second_edge"),
    ("M32_one_occurrence_is_not_a_model", "oneOcc_bill"),
    ("M33_one_occurrence_has_a_third_place", "oneOcc_no_third"),
    ("M34_one_occurrence_has_a_second_edge", "oneOcc_no_second_edge"),
    ("M35_a_third_place_is_forced", "third_not_forced"),
    ("M36_a_second_edge_is_forced", "second_edge_not_forced"),
    ("M37_an_initial_object_with_a_second_edge", "bill_leaves_open"),
    ("M38_the_bill_forces_equal_points", "ne_forced"),
    ("M39_embeds_without_the_bill", "beginning_embeds"),
    ("M40_one_way_from_a_count_that_is_not_lowered", "step_oneway"),
    ("M41_step_carries_the_bill_without_strict_rise", "step_carries_beginning"),
    ("M42_add_one_read_backwards", "succ_step_raises"),
    ("M43_add_one_lowers", "succ_step_raises"),
    ("M44_looping_step_without_a_loop", "loop_step_not_oneway"),
    ("M45_looping_step_strictly_raises", "loop_step_not_oneway"),
];

/// Counterexamples, checked inside the mutant against the mutated theorem itself.
const WITNESSES: &[(&str, &str)] = &[
    (
        "M1_ends_are_sources_only",
        "(related_are_ends (fun _ : Unit => false) (fun _ => true) (x := false) (y := true) ⟨(), rfl, rfl⟩).2.elim fun _ h => Bool.noConfusion (show false = true from h)",
    ),
    (
        "M2_supported_when_some_place_is_an_end",
        "support_can_fail ⟨some false, (), Or.inl rfl⟩",
    ),
    (
        "M3_ends_without_a_related_pair",
        "(related_are_ends (fun _ : Unit => some false) (fun _ => some true) (x := none) (y := none)).1.elim fun _ h => h.elim (fun e => nomatch (show some false = none from e)) (fun e => nomatch (show some true = none from e))",
    ),
    (
        "M4_every_place_is_unrelated",
        "(unoccupied_unrelated (fun _ : Unit => false) (fun _ => true) (v := false)).1 true ⟨(), rfl, rfl⟩",
    ),
    (
        "M5_ends_are_the_image_of_the_source_map",
        "((isEnd_iff_glue (fun _ : Unit => false) (fun _ => true) true).1 ⟨(), Or.inr rfl⟩).elim fun _ h => Bool.noConfusion (show false = true from h)",
    ),
    (
        "M6_supported_iff_sources_reach_every_place",
        "((supported_iff_glue_onto (fun _ : Unit => false) (fun _ => true)).1 (fun v => ⟨(), by cases v <;> first | exact Or.inl rfl | exact Or.inr rfl⟩) true).elim fun _ h => Bool.noConfusion (show false = true from h)",
    ),
    (
        "M7_all_classes_of_ends_are_one",
        "Bool.noConfusion (show false = true from congrArg (ofEnds (fun _ : Unit => false) (fun _ => true)) (ofEnds_injective (fun _ : Unit => false) (fun _ => true) (Quot.mk _ ((), false)) (Quot.mk _ ((), true))))",
    ),
    (
        "M8_classes_reach_every_place_iff_sources_do",
        "((ofEnds_onto_iff_supported (fun _ : Unit => false) (fun _ => true)).1 (fun v => ⟨Quot.mk _ ((), v), by cases v <;> rfl⟩) true).elim fun _ h => Bool.noConfusion (show false = true from h)",
    ),
    (
        "M9_support_never_fails",
        "(support_can_fail none).elim fun _ h => h.elim (fun e => nomatch (show some false = none from e)) (fun e => nomatch (show some true = none from e))",
    ),
    (
        "M10_rehousing_along_any_map_keeps_the_relation",
        "((rehouse_rel (fun _ : Unit => false) (fun _ => true) (fun _ : Bool => ()) false false).1 ⟨(), rfl, rfl⟩).elim fun _ h => Bool.noConfusion (show true = false from h.2)",
    ),
    (
        "M11_every_place_is_outside",
        "rehouse_outside (fun _ : Unit => false) (fun _ => true) (fun b : Bool => b) false ⟨(), Or.inl rfl⟩",
    ),
    (
        "M12_rehousing_along_any_map_keeps_irreflexivity",
        "(rehouse_irrefl (fun _ : Unit => false) (fun _ => true) (fun _ : Bool => ())).2 (fun _ hx => hx.elim fun _ h => Bool.noConfusion (show false = true from h.1.trans h.2.symm)) () ⟨(), rfl, rfl⟩",
    ),
    (
        "M13_a_loop_without_merging",
        "(merge_makes_loop (fun _ : Unit => false) (fun _ => true) (fun b : Bool => b) ()).elim fun _ h => Bool.noConfusion (show true = false from h.2)",
    ),
    (
        "M14_collapse_keeps_irreflexivity",
        "collapse_not_rehousing.2 () ⟨(), rfl, rfl⟩",
    ),
    (
        "M15_support_after_any_map",
        "(((rehouse_supported_iff (fun _ : Unit => some false) (fun _ => some true) (fun v : Option Bool => v.getD false)).1 (fun v => ⟨(), by cases v <;> first | exact Or.inl rfl | exact Or.inr rfl⟩)).1 none).elim fun _ h => h.elim (fun e => nomatch (show some false = none from e)) (fun e => nomatch (show some true = none from e))",
    ),
    (
        "M16_support_after_a_map_that_misses_a_place",
        "(((rehouse_supported_iff (fun _ : Unit => false) (fun _ => true) (fun b : Bool => some b) (fun _ _ h => Option.some.inj h)).2 (fun v => ⟨(), by cases v <;> first | exact Or.inl rfl | exact Or.inr rfl⟩)) none).elim fun _ h => h.elim (fun e => nomatch (show some false = none from e)) (fun e => nomatch (show some true = none from e))",
    ),
    (
        "M17_gluing_with_the_ends_exchanged_is_the_identity",
        "Bool.noConfusion (show true = false from congrArg Prod.snd (own_ends_glue_id ((), false)))",
    ),
    (
        "M18_supported_by_source_ends_alone",
        "(own_ends_supported Unit ((), true)).elim fun _ h => h.elim (fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e)) (fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e))",
    ),
    (
        "M19_unglued_ends_related_both_ways",
        "(own_ends_asymm Unit (endS ()) (endT ()) (quiver_token endS endT ())).elim fun _ h => Bool.noConfusion (show false = true from congrArg Prod.snd h.1)",
    ),
    (
        "M20_one_occurrence_with_both_edges",
        "Bool.noConfusion (show true = false from congrArg Prod.snd ((initial_edge_iff oneOcc_initial (endT ()) (endS ())).1 (Or.inr (quiver_token endS endT ()))).1)",
    ),
    (
        "M21_designated_points_equal",
        "Bool.noConfusion (show false = true from congrArg Prod.snd oneOcc_ne)",
    ),
    (
        "M22_the_edge_runs_backwards",
        "Bool.noConfusion (show false = true from congrArg Prod.snd ((oneOcc_edge_iff (endS ()) (endT ())).1 (quiver_token endS endT ())).1)",
    ),
    (
        "M23_isomorphic_to_the_both_ways_pair",
        "oneOcc_iso_d2.elim fun _ hg => hg.elim fun g _ => (show qRel endS endT (g.f true) (g.f false) from g.hr true false (Or.inr ⟨rfl, rfl⟩)).elim fun _ h => Bool.noConfusion (show false = true from congrArg Prod.snd (h.1.trans g.hb))",
    ),
    (
        "M24_the_two_morphisms_agree",
        "Bool.noConfusion (show false = true from congrArg (fun h => h.f (true, false)) twoOccA_ne_twoOccB)",
    ),
    (
        "M25_two_occurrences_are_initial",
        "twoOccA_ne_twoOccB (initial_unique twoOcc_not_initial twoOccA twoOccB)",
    ),
    (
        "M26_forced_read_backwards",
        "ne_forced ⟨Bool, fun _ _ => True, false, true, trivial⟩ (fun e => Bool.noConfusion e) false trivial",
    ),
    (
        "M27_countermodel_outside_the_bill",
        "not_forced_of_model (fun _ : PtdRel => False) (fun _ => False) d2 (fun h => h) (fun _ h => h)",
    ),
    (
        "M28_countermodel_in_which_the_fact_holds",
        "not_forced_of_model (fun _ : PtdRel => True) (fun _ => True) d2 trivial (fun _ _ => trivial)",
    ),
    (
        "M29_bill_without_irreflexivity",
        "ne_forced loop trivial rfl",
    ),
    (
        "M30_third_place_differs_from_one_point_only",
        "oneOcc_no_third ⟨endS (), Or.inr (fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e))⟩",
    ),
    (
        "M31_second_edge_is_any_edge",
        "oneOcc_no_second_edge ⟨oneOcc.a, oneOcc.b, oneOcc.w⟩",
    ),
    (
        "M32_one_occurrence_is_not_a_model",
        "oneOcc_bill (fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x)",
    ),
    (
        "M33_one_occurrence_has_a_third_place",
        "oneOcc_no_third.elim fun x hx => match x, hx with | ((), false), hx => hx.1 rfl | ((), true), hx => hx.2 rfl",
    ),
    (
        "M34_one_occurrence_has_a_second_edge",
        "oneOcc_no_second_edge.elim fun x hx => hx.elim fun y h => h.2 ((oneOcc_edge_iff x y).1 h.1)",
    ),
    (
        "M35_a_third_place_is_forced",
        "oneOcc_no_third (third_not_forced oneOcc oneOcc_bill)",
    ),
    (
        "M36_a_second_edge_is_forced",
        "oneOcc_no_second_edge (second_edge_not_forced oneOcc oneOcc_bill)",
    ),
    (
        "M37_an_initial_object_with_a_second_edge",
        "bill_leaves_open.1.elim fun _ hP => hP.2.elim fun x hx => hx.elim fun y h => h.2 ((initial_edge_iff hP.1 x y).1 h.1)",
    ),
    (
        "M38_the_bill_forces_equal_points",
        "Bool.noConfusion (show false = true from congrArg Prod.snd (ne_forced oneOcc oneOcc_bill))",
    ),
    (
        "M39_embeds_without_the_bill",
        "Bool.noConfusion (show false = true from congrArg Prod.snd (beginning_embeds loop ⟨fun _ => (), rfl, rfl, fun _ _ _ => trivial⟩ (endS ()) (endT ()) rfl))",
    ),
    (
        "M40_one_way_from_a_count_that_is_not_lowered",
        "(step_oneway (fun _ _ : Unit => True) (fun _ => 0) (fun _ _ _ => Nat.le_refl 0)).1 () trivial",
    ),
    (
        "M41_step_carries_the_bill_without_strict_rise",
        "(step_carries_beginning (fun _ _ : Unit => True) (fun _ => 0) (fun _ _ _ => Nat.le_refl 0) () () trivial).1 () trivial",
    ),
    (
        "M42_add_one_read_backwards",
        "absurd (succ_step_raises 1 0 rfl) (by decide)",
    ),
    (
        "M43_add_one_lowers",
        "absurd (succ_step_raises 0 1 rfl) (by decide)",
    ),
    (
        "M44_looping_step_without_a_loop",
        "loop_step_not_oneway.2 (fun _ h => h)",
    ),
    (
        "M45_looping_step_strictly_raises",
        "Nat.lt_irrefl 0 (loop_step_not_oneway.1 () () trivial)",
    ),
];

const WITNESS_HEADER: &str = r#"
-- witness block
namespace WitnessedDifference.Beginning
open WitnessedDifference.PointedInitiality
open WitnessedDifference.PointingFloor
  (qRel endS endT glue quiver_token quiver_irrefl_iff own_ends_noloop)
"#;

fn labels(table: &[(&'static str, &'static str)]) -> BTreeSet<&'static str> {
    table.iter().map(|(label, _)| *label).collect()
}

fn mutation(label: &str) -> (&'static str, &'static str) {
    MUTATIONS.iter().find(|m| m.0 == label).map(|m| (m.1, m.2)).unwrap_or_else(|| panic!("no mutation {label}"))
}

/// Names of the theorems declared at the start of a line (`theorem <name>`, dots allowed).
fn theorem_names(source: &str) -> Vec<String> {
    source
        .lines()
        .filter_map(|line| line.strip_prefix("theorem"))
        .filter(|rest| rest.starts_with(char::is_whitespace))
        .map(|rest| rest.trim_start().chars().take_while(|c| c.is_alphanumeric() || *c == '_' || *c == '.').collect::<String>())
        .filter(|name| !name.is_empty())
        .collect()
}

fn with_witness(module: &str, term: &str) -> String {
    format!("{module}{WITNESS_HEADER}example : False :=\n  {term}\nend WitnessedDifference.Beginning\n")
}

fn placeholder_lines(out: &str) -> Vec<usize> {
    let mut lines = located(out, MUTANT_FILE, "warning: declaration uses `sorry`");
    lines.extend(located(out, MUTANT_FILE, "warning: declaration uses 'sorry'"));
    lines
}

// ---- checks of the tables that need no Lean

#[test]
fn every_mutant_has_a_witness_and_a_target() {
    let mutants: BTreeSet<&str> = MUTATIONS.iter().map(|m| m.0).collect();
    assert_eq!(mutants.len(), MUTATIONS.len());
    assert_eq!(labels(WITNESSES), mutants);
    assert_eq!(labels(COVERS), mutants);
    assert_eq!(WITNESSES.len(), MUTATIONS.len());
    assert_eq!(COVERS.len(), MUTATIONS.len());
}

#[test]
fn every_mutation_site_occurs_once() {
    HARNESS.assert_table_well_formed(MUTATIONS);
}

#[test]
fn every_theorem_is_covered() {
    let names = theorem_names(&HARNESS.original());
    assert_eq!(names.len(), 35);
    let covered: BTreeSet<&str> = COVERS.iter().map(|(_, name)| *name).collect();
    assert_eq!(covered, names.iter().map(String::as_str).collect::<BTreeSet<_>>());
}

#[test]
fn witnesses_use_the_covered_theorem() {
    for (label, term) in WITNESSES {
        let covered = COVERS.iter().find(|(l, _)| l == label).map(|(_, name)| *name).expect("a target");
        assert!(has_word(term, covered), "{label}");
    }
}

#[test]
fn witnesses_name_no_placeholder() {
    for (label, term) in WITNESSES {
        assert!(!has_word(term, "sorry") && !has_word(term, "admit"), "{label}");
    }
}

// ---- checks that compile with Lean

#[test]
fn original_compiles() {
    HARNESS.assert_original_compiles();
}

#[test]
fn mutations_fail_to_compile() {
    HARNESS.assert_mutations_fail(MUTATIONS);
}

#[test]
fn witnessed_mutants_are_false_statements() {
    if !gate_on("witnessed_mutants_are_false_statements") {
        return;
    }
    let original = HARNESS.original();
    let mut faults = Vec::new();
    for (label, term) in WITNESSES {
        let (old, new) = mutation(label);
        let mutant = original.replacen(old, new, 1);
        let block_start = mutant.matches('\n').count() + 2;
        let result = HARNESS.compile(&with_witness(&mutant, term));
        let lines = located(&result.out, MUTANT_FILE, "error");
        if result.ok() {
            faults.push(format!("{label} still compiles"));
        } else if lines.is_empty() {
            faults.push(format!("{label}: no located error\n{}", result.out));
        } else if lines.iter().max().map_or(true, |m| *m >= block_start) {
            faults.push(format!("{label}: the witness does not refute the mutated statement (inconclusive)\n{}", result.out));
        } else if placeholder_lines(&result.out).iter().any(|n| *n >= block_start) {
            faults.push(format!("{label}: the witness uses a placeholder\n{}", result.out));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}

/// Control of the witness check: on the unmutated module every witness is an error inside the
/// appended block, so the check above cannot pass by accident.
#[test]
fn witness_block_alone_is_rejected_on_the_original() {
    if !gate_on("witness_block_alone_is_rejected_on_the_original") {
        return;
    }
    let original = HARNESS.original();
    let block_start = original.matches('\n').count() + 2;
    let mut faults = Vec::new();
    for (label, term) in WITNESSES {
        let result = HARNESS.compile(&with_witness(&original, term));
        let lines = located(&result.out, MUTANT_FILE, "error");
        if result.ok() {
            faults.push(format!("{label}: False from the original"));
        } else if lines.iter().min().map_or(true, |m| *m < block_start) {
            faults.push(format!("{label}\n{}", result.out));
        }
    }
    assert!(faults.is_empty(), "{}", faults.join("\n"));
}
