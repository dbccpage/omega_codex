"""Statement mutations of Beginning that must fail to compile.

Each mutation changes a definition or a theorem statement so that a statement of the module
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. The unmutated source is compiled first as a control: without it a broken build would
reject every mutant. Gated like the other real-Lean mutation tests. The module imports
PointingFloor, so the library build must exist under .lake/build/lib/lean.

Two kinds of evidence, as in tests/test_pointing_floor_mutations.py. A nonzero return code
shows only that the mutant does not compile, not why: a mutant that drops a hypothesis also
breaks the proof that uses it. So every mutant also has a WITNESSES entry. The test appends
to the mutant one `example : False` that applies a mutated theorem itself to a concrete
counterexample (one occurrence between the two Booleans, the one-point place sort, the
looping step on one state). The mutated theorem enters the environment even though its proof
fails, so the example type-checks only if the mutated statement elaborates as written and
the named instance refutes it. The test then requires every error of the mutant to lie
before the appended block, and rejects a witness that is or uses a placeholder.

COVERS names, for every mutant, the theorem whose mutated statement the witness refutes.
Every theorem of the module is covered by at least one mutant.

Variants that are deliberately absent:
- `GlueKer` replaced by equality of ends, and `oneOcc` pointed from the target end to the
  source end: the definitions that use them no longer elaborate, so no later statement is
  left to refute;
- `oneOcc_initial` stated of `twoOcc`: the object is defined after the theorem. M20 gives
  the one-occurrence object both edges instead, and M27 states initiality of `twoOcc`;
- `collapse` replaced by an injective map: there is none into `Unit`;
- the second half of `bill_leaves_open` stated of an initial object: M40 covers the first
  half, and the second would need the carrier statement of PointedInitiality unpacked.
"""
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/Beginning.lean"

MUTATIONS = {
    "M1_ends_are_sources_only": [
        "def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v ∨ t o = v\n",
        "def IsEnd {Oc V : Type} (s t : Oc → V) (v : V) : Prop := ∃ o, s o = v\n",
    ],
    "M2_supported_when_some_place_is_an_end": [
        "def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∀ v, IsEnd s t v\n",
        "def Supported {Oc V : Type} (s t : Oc → V) : Prop := ∃ v, IsEnd s t v\n",
    ],
    "M3_ends_without_a_related_pair": [
        "theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} (h : qRel s t x y) :\n",
        "theorem related_are_ends {Oc V : Type} (s t : Oc → V) {x y : V} :\n",
    ],
    "M4_every_place_is_unrelated": [
        "theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} (h : ¬ IsEnd s t v) :\n",
        "theorem unoccupied_unrelated {Oc V : Type} (s t : Oc → V) {v : V} :\n",
    ],
    "M5_ends_are_the_image_of_the_source_map": [
        "    IsEnd s t v ↔ ∃ p, glue s t p = v := by\n",
        "    IsEnd s t v ↔ ∃ o, s o = v := by\n",
    ],
    "M6_supported_iff_sources_reach_every_place": [
        "    Supported s t ↔ ∀ v, ∃ p, glue s t p = v :=\n",
        "    Supported s t ↔ ∀ v, ∃ o, s o = v :=\n",
    ],
    "M7_all_classes_of_ends_are_one": [
        "    ∀ u w : Quot (GlueKer s t), ofEnds s t u = ofEnds s t w → u = w := by\n",
        "    ∀ u w : Quot (GlueKer s t), u = w := by\n",
    ],
    "M8_classes_reach_every_place_iff_sources_do": [
        "    (∀ v, ∃ u, ofEnds s t u = v) ↔ Supported s t := by\n",
        "    (∀ v, ∃ u, ofEnds s t u = v) ↔ ∀ v, ∃ o, s o = v := by\n",
    ],
    "M9_support_never_fails": [
        "    ¬ Supported (fun _ : Unit => some false) (fun _ : Unit => some true) := by\n",
        "    Supported (fun _ : Unit => some false) (fun _ : Unit => some true) := by\n",
    ],
    "M10_rehousing_along_any_map_keeps_the_relation": [
        "    (hj : ∀ x y, j x = j y → x = y) (x y : V) :\n",
        "    (x y : V) :\n",
    ],
    "M11_every_place_is_outside": [
        "    (h : ∀ x, j x ≠ v') : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v' := by\n",
        "    : ¬ IsEnd (fun o => j (s o)) (fun o => j (t o)) v' := by\n",
    ],
    "M12_rehousing_along_any_map_keeps_irreflexivity": [
        "theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V')\n"
        "    (hj : ∀ x y, j x = j y → x = y) :\n",
        "theorem rehouse_irrefl {Oc V V' : Type} (s t : Oc → V) (j : V → V') :\n",
    ],
    "M13_a_loop_without_merging": [
        "theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc)\n"
        "    (h : j (s o) = j (t o)) :\n",
        "theorem merge_makes_loop {Oc V V' : Type} (s t : Oc → V) (j : V → V') (o : Oc) :\n",
    ],
    "M14_collapse_keeps_irreflexivity": [
        "      ¬ Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=\n",
        "      Irrefl (qRel (fun o : Unit => collapse (endS o)) (fun o : Unit => collapse (endT o))) :=\n",
    ],
    "M15_support_after_any_map": [
        "theorem rehouse_supported_iff {Oc V V' : Type} (s t : Oc → V) (j : V → V')\n"
        "    (hj : ∀ x y, j x = j y → x = y) :\n",
        "theorem rehouse_supported_iff {Oc V V' : Type} (s t : Oc → V) (j : V → V') :\n",
    ],
    "M16_support_after_a_map_that_misses_a_place": [
        "      Supported s t ∧ ∀ v', ∃ x, j x = v' := by\n",
        "      Supported s t := by\n",
    ],
    "M17_gluing_with_the_ends_exchanged_is_the_identity": [
        "theorem own_ends_glue_id {Oc : Type} (p : Oc × Bool) : glue (endS (Oc := Oc)) endT p = p := by\n",
        "theorem own_ends_glue_id {Oc : Type} (p : Oc × Bool) : glue (endT (Oc := Oc)) endS p = p := by\n",
    ],
    "M18_supported_by_source_ends_alone": [
        "theorem own_ends_supported (Oc : Type) : Supported (endS (Oc := Oc)) endT :=\n",
        "theorem own_ends_supported (Oc : Type) : Supported (endS (Oc := Oc)) endS :=\n",
    ],
    "M19_unglued_ends_related_both_ways": [
        "    ∀ x y, qRel (endS (Oc := Oc)) endT x y → ¬ qRel (endS (Oc := Oc)) endT y x := by\n",
        "    ∀ x y, qRel (endS (Oc := Oc)) endT x y → qRel (endS (Oc := Oc)) endT y x := by\n",
    ],
    "M20_one_occurrence_with_both_edges": [
        "def oneOcc : PtdRel := ⟨Unit × Bool, qRel endS endT, endS (), endT (), quiver_token endS endT ()⟩\n",
        "def oneOcc : PtdRel := ⟨Unit × Bool, fun x y => qRel endS endT x y ∨ qRel endS endT y x, "
        "endS (), endT (), Or.inl (quiver_token endS endT ())⟩\n",
    ],
    "M21_designated_points_equal": [
        "theorem oneOcc_ne : oneOcc.a ≠ oneOcc.b := initial_a_ne_b oneOcc_initial\n",
        "theorem oneOcc_ne : oneOcc.a = oneOcc.b := initial_a_ne_b oneOcc_initial\n",
    ],
    "M22_the_edge_runs_backwards": [
        "theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.a ∧ y = oneOcc.b :=\n",
        "theorem oneOcc_edge_iff (x y : oneOcc.X) : oneOcc.r x y ↔ x = oneOcc.b ∧ y = oneOcc.a :=\n",
    ],
    "M23_isomorphic_to_the_both_ways_pair": [
        "    ∃ (f : Hom oneOcc d2) (g : Hom d2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH d2 := by\n",
        "    ∃ (f : Hom oneOcc s2) (g : Hom s2 oneOcc), comp g f = idH oneOcc ∧ comp f g = idH s2 := by\n",
    ],
    "M24_the_two_morphisms_agree": [
        "theorem twoOccA_ne_twoOccB : twoOccA ≠ twoOccB := by\n",
        "theorem twoOccA_ne_twoOccB : twoOccA = twoOccB := by\n",
    ],
    "M25_two_occurrences_are_initial": [
        "theorem twoOcc_not_initial : ¬ Initial twoOcc := by\n",
        "theorem twoOcc_not_initial : Initial twoOcc := by\n",
    ],
    "M26_forced_read_backwards": [
        "def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, bill m → fact m\n",
        "def Forced {M : Type 1} (bill fact : M → Prop) : Prop := ∀ m, fact m → bill m\n",
    ],
    "M27_countermodel_outside_the_bill": [
        "theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M) (hm : bill m)\n",
        "theorem not_forced_of_model {M : Type 1} (bill fact : M → Prop) (m : M)\n",
    ],
    "M28_countermodel_in_which_the_fact_holds": [
        "    (hf : ¬ fact m) : ¬ Forced bill fact := fun h => hf (h m hm)\n",
        "    : ¬ Forced bill fact := fun h => hf (h m hm)\n",
    ],
    "M29_bill_without_irreflexivity": [
        "def beginningBill (P : PtdRel) : Prop := Irrefl P.r\n",
        "def beginningBill (P : PtdRel) : Prop := True\n",
    ],
    "M30_third_place_differs_from_one_point_only": [
        "def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∧ x ≠ P.b\n",
        "def HasThird (P : PtdRel) : Prop := ∃ x : P.X, x ≠ P.a ∨ x ≠ P.b\n",
    ],
    "M31_second_edge_is_any_edge": [
        "def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y ∧ ¬ (x = P.a ∧ y = P.b)\n",
        "def HasSecondEdge (P : PtdRel) : Prop := ∃ x y : P.X, P.r x y\n",
    ],
    "M32_one_occurrence_is_not_a_model": [
        "theorem oneOcc_bill : beginningBill oneOcc :=\n",
        "theorem oneOcc_bill : ¬ beginningBill oneOcc :=\n",
    ],
    "M33_one_occurrence_has_a_third_place": [
        "theorem oneOcc_no_third : ¬ HasThird oneOcc := by\n",
        "theorem oneOcc_no_third : HasThird oneOcc := by\n",
    ],
    "M34_one_occurrence_has_a_second_edge": [
        "theorem oneOcc_no_second_edge : ¬ HasSecondEdge oneOcc := by\n",
        "theorem oneOcc_no_second_edge : HasSecondEdge oneOcc := by\n",
    ],
    "M35_a_third_place_is_forced": [
        "theorem third_not_forced : ¬ Forced beginningBill HasThird :=\n",
        "theorem third_not_forced : Forced beginningBill HasThird :=\n",
    ],
    "M36_a_second_edge_is_forced": [
        "theorem second_edge_not_forced : ¬ Forced beginningBill HasSecondEdge :=\n",
        "theorem second_edge_not_forced : Forced beginningBill HasSecondEdge :=\n",
    ],
    "M37_an_initial_object_with_a_second_edge": [
        "    (∃ P, beginningBill P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) := by\n",
        "    (∃ P, Initial P ∧ HasSecondEdge P) ∧ (∃ P, beginningBill P ∧ HasThird P) := by\n",
    ],
    "M38_the_bill_forces_equal_points": [
        "theorem ne_forced : Forced beginningBill (fun P => P.a ≠ P.b) :=\n",
        "theorem ne_forced : Forced beginningBill (fun P => P.a = P.b) :=\n",
    ],
    "M39_embeds_without_the_bill": [
        "theorem beginning_embeds (T : PtdRel) (hT : beginningBill T) (h : Hom oneOcc T) :\n",
        "theorem beginning_embeds (T : PtdRel) (h : Hom oneOcc T) :\n",
    ],
    "M40_one_way_from_a_count_that_is_not_lowered": [
        "    (hmu : ∀ x y, step x y → mu x < mu y) :\n",
        "    (hmu : ∀ x y, step x y → mu x ≤ mu y) :\n",
    ],
    "M41_step_carries_the_bill_without_strict_rise": [
        "    (hmu : ∀ x y, step x y → mu x < mu y) (s s' : S) (h : step s s') :\n",
        "    (hmu : ∀ x y, step x y → mu x ≤ mu y) (s s' : S) (h : step s s') :\n",
    ],
    "M42_add_one_read_backwards": [
        "def succStep : Nat → Nat → Prop := fun x y => y = x + 1\n",
        "def succStep : Nat → Nat → Prop := fun x y => x = y + 1\n",
    ],
    "M43_add_one_lowers": [
        "theorem succ_step_raises : ∀ x y : Nat, succStep x y → x < y :=\n",
        "theorem succ_step_raises : ∀ x y : Nat, succStep x y → y < x :=\n",
    ],
    "M44_looping_step_without_a_loop": [
        "def loopStep : Unit → Unit → Prop := fun _ _ => True\n",
        "def loopStep : Unit → Unit → Prop := fun _ _ => False\n",
    ],
    "M45_looping_step_strictly_raises": [
        "    (∀ x y : Unit, loopStep x y → (fun _ : Unit => 0) x ≤ (fun _ : Unit => 0) y) ∧\n",
        "    (∀ x y : Unit, loopStep x y → (fun _ : Unit => 0) x < (fun _ : Unit => 0) y) ∧\n",
    ],
}

# The theorem whose mutated statement each witness refutes.
COVERS = {
    "M1_ends_are_sources_only": "related_are_ends",
    "M2_supported_when_some_place_is_an_end": "support_can_fail",
    "M3_ends_without_a_related_pair": "related_are_ends",
    "M4_every_place_is_unrelated": "unoccupied_unrelated",
    "M5_ends_are_the_image_of_the_source_map": "isEnd_iff_glue",
    "M6_supported_iff_sources_reach_every_place": "supported_iff_glue_onto",
    "M7_all_classes_of_ends_are_one": "ofEnds_injective",
    "M8_classes_reach_every_place_iff_sources_do": "ofEnds_onto_iff_supported",
    "M9_support_never_fails": "support_can_fail",
    "M10_rehousing_along_any_map_keeps_the_relation": "rehouse_rel",
    "M11_every_place_is_outside": "rehouse_outside",
    "M12_rehousing_along_any_map_keeps_irreflexivity": "rehouse_irrefl",
    "M13_a_loop_without_merging": "merge_makes_loop",
    "M14_collapse_keeps_irreflexivity": "collapse_not_rehousing",
    "M15_support_after_any_map": "rehouse_supported_iff",
    "M16_support_after_a_map_that_misses_a_place": "rehouse_supported_iff",
    "M17_gluing_with_the_ends_exchanged_is_the_identity": "own_ends_glue_id",
    "M18_supported_by_source_ends_alone": "own_ends_supported",
    "M19_unglued_ends_related_both_ways": "own_ends_asymm",
    "M20_one_occurrence_with_both_edges": "oneOcc_initial",
    "M21_designated_points_equal": "oneOcc_ne",
    "M22_the_edge_runs_backwards": "oneOcc_edge_iff",
    "M23_isomorphic_to_the_both_ways_pair": "oneOcc_iso_d2",
    "M24_the_two_morphisms_agree": "twoOccA_ne_twoOccB",
    "M25_two_occurrences_are_initial": "twoOcc_not_initial",
    "M26_forced_read_backwards": "ne_forced",
    "M27_countermodel_outside_the_bill": "not_forced_of_model",
    "M28_countermodel_in_which_the_fact_holds": "not_forced_of_model",
    "M29_bill_without_irreflexivity": "ne_forced",
    "M30_third_place_differs_from_one_point_only": "oneOcc_no_third",
    "M31_second_edge_is_any_edge": "oneOcc_no_second_edge",
    "M32_one_occurrence_is_not_a_model": "oneOcc_bill",
    "M33_one_occurrence_has_a_third_place": "oneOcc_no_third",
    "M34_one_occurrence_has_a_second_edge": "oneOcc_no_second_edge",
    "M35_a_third_place_is_forced": "third_not_forced",
    "M36_a_second_edge_is_forced": "second_edge_not_forced",
    "M37_an_initial_object_with_a_second_edge": "bill_leaves_open",
    "M38_the_bill_forces_equal_points": "ne_forced",
    "M39_embeds_without_the_bill": "beginning_embeds",
    "M40_one_way_from_a_count_that_is_not_lowered": "step_oneway",
    "M41_step_carries_the_bill_without_strict_rise": "step_carries_beginning",
    "M42_add_one_read_backwards": "succ_step_raises",
    "M43_add_one_lowers": "succ_step_raises",
    "M44_looping_step_without_a_loop": "loop_step_not_oneway",
    "M45_looping_step_strictly_raises": "loop_step_not_oneway",
}

_NO_NONE = ("fun _ h => h.elim (fun e => nomatch (show some false = none from e)) "
            "(fun e => nomatch (show some true = none from e))")
_BOTH = "fun v => ⟨(), by cases v <;> first | exact Or.inl rfl | exact Or.inr rfl⟩"

# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    "M1_ends_are_sources_only":
        "(related_are_ends (fun _ : Unit => false) (fun _ => true) (x := false) (y := true) ⟨(), rfl, rfl⟩).2.elim "
        "fun _ h => Bool.noConfusion (show false = true from h)",
    "M2_supported_when_some_place_is_an_end":
        "support_can_fail ⟨some false, (), Or.inl rfl⟩",
    "M3_ends_without_a_related_pair":
        "(related_are_ends (fun _ : Unit => some false) (fun _ => some true) (x := none) (y := none)).1.elim "
        + _NO_NONE,
    "M4_every_place_is_unrelated":
        "(unoccupied_unrelated (fun _ : Unit => false) (fun _ => true) (v := false)).1 true ⟨(), rfl, rfl⟩",
    "M5_ends_are_the_image_of_the_source_map":
        "((isEnd_iff_glue (fun _ : Unit => false) (fun _ => true) true).1 ⟨(), Or.inr rfl⟩).elim "
        "fun _ h => Bool.noConfusion (show false = true from h)",
    "M6_supported_iff_sources_reach_every_place":
        "((supported_iff_glue_onto (fun _ : Unit => false) (fun _ => true)).1 (" + _BOTH + ") true).elim "
        "fun _ h => Bool.noConfusion (show false = true from h)",
    "M7_all_classes_of_ends_are_one":
        "Bool.noConfusion (show false = true from congrArg (ofEnds (fun _ : Unit => false) (fun _ => true)) "
        "(ofEnds_injective (fun _ : Unit => false) (fun _ => true) (Quot.mk _ ((), false)) (Quot.mk _ ((), true))))",
    "M8_classes_reach_every_place_iff_sources_do":
        "((ofEnds_onto_iff_supported (fun _ : Unit => false) (fun _ => true)).1 "
        "(fun v => ⟨Quot.mk _ ((), v), by cases v <;> rfl⟩) true).elim "
        "fun _ h => Bool.noConfusion (show false = true from h)",
    "M9_support_never_fails":
        "(support_can_fail none).elim " + _NO_NONE,
    "M10_rehousing_along_any_map_keeps_the_relation":
        "((rehouse_rel (fun _ : Unit => false) (fun _ => true) (fun _ : Bool => ()) false false).1 ⟨(), rfl, rfl⟩).elim "
        "fun _ h => Bool.noConfusion (show true = false from h.2)",
    "M11_every_place_is_outside":
        "rehouse_outside (fun _ : Unit => false) (fun _ => true) (fun b : Bool => b) false ⟨(), Or.inl rfl⟩",
    "M12_rehousing_along_any_map_keeps_irreflexivity":
        "(rehouse_irrefl (fun _ : Unit => false) (fun _ => true) (fun _ : Bool => ())).2 "
        "(fun _ hx => hx.elim fun _ h => Bool.noConfusion (show false = true from h.1.trans h.2.symm)) () ⟨(), rfl, rfl⟩",
    "M13_a_loop_without_merging":
        "(merge_makes_loop (fun _ : Unit => false) (fun _ => true) (fun b : Bool => b) ()).elim "
        "fun _ h => Bool.noConfusion (show true = false from h.2)",
    "M14_collapse_keeps_irreflexivity":
        "collapse_not_rehousing.2 () ⟨(), rfl, rfl⟩",
    "M15_support_after_any_map":
        "(((rehouse_supported_iff (fun _ : Unit => some false) (fun _ => some true) "
        "(fun v : Option Bool => v.getD false)).1 (" + _BOTH + ")).1 none).elim " + _NO_NONE,
    "M16_support_after_a_map_that_misses_a_place":
        "(((rehouse_supported_iff (fun _ : Unit => false) (fun _ => true) (fun b : Bool => some b) "
        "(fun _ _ h => Option.some.inj h)).2 (" + _BOTH + ")) none).elim " + _NO_NONE,
    "M17_gluing_with_the_ends_exchanged_is_the_identity":
        "Bool.noConfusion (show true = false from congrArg Prod.snd (own_ends_glue_id ((), false)))",
    "M18_supported_by_source_ends_alone":
        "(own_ends_supported Unit ((), true)).elim fun _ h => h.elim "
        "(fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e)) "
        "(fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e))",
    "M19_unglued_ends_related_both_ways":
        "(own_ends_asymm Unit (endS ()) (endT ()) (quiver_token endS endT ())).elim "
        "fun _ h => Bool.noConfusion (show false = true from congrArg Prod.snd h.1)",
    "M20_one_occurrence_with_both_edges":
        "Bool.noConfusion (show true = false from congrArg Prod.snd "
        "((initial_edge_iff oneOcc_initial (endT ()) (endS ())).1 (Or.inr (quiver_token endS endT ()))).1)",
    "M21_designated_points_equal":
        "Bool.noConfusion (show false = true from congrArg Prod.snd oneOcc_ne)",
    "M22_the_edge_runs_backwards":
        "Bool.noConfusion (show false = true from congrArg Prod.snd "
        "((oneOcc_edge_iff (endS ()) (endT ())).1 (quiver_token endS endT ())).1)",
    "M23_isomorphic_to_the_both_ways_pair":
        "oneOcc_iso_d2.elim fun _ hg => hg.elim fun g _ => "
        "(show qRel endS endT (g.f true) (g.f false) from g.hr true false (Or.inr ⟨rfl, rfl⟩)).elim "
        "fun _ h => Bool.noConfusion (show false = true from congrArg Prod.snd (h.1.trans g.hb))",
    "M24_the_two_morphisms_agree":
        "Bool.noConfusion (show false = true from congrArg (fun h => h.f (true, false)) twoOccA_ne_twoOccB)",
    "M25_two_occurrences_are_initial":
        "twoOccA_ne_twoOccB (initial_unique twoOcc_not_initial twoOccA twoOccB)",
    "M26_forced_read_backwards":
        "ne_forced ⟨Bool, fun _ _ => True, false, true, trivial⟩ (fun e => Bool.noConfusion e) false trivial",
    "M27_countermodel_outside_the_bill":
        "not_forced_of_model (fun _ : PtdRel => False) (fun _ => False) d2 (fun h => h) (fun _ h => h)",
    "M28_countermodel_in_which_the_fact_holds":
        "not_forced_of_model (fun _ : PtdRel => True) (fun _ => True) d2 trivial (fun _ _ => trivial)",
    "M29_bill_without_irreflexivity":
        "ne_forced loop trivial rfl",
    "M30_third_place_differs_from_one_point_only":
        "oneOcc_no_third ⟨endS (), Or.inr (fun e => Bool.noConfusion (show false = true from congrArg Prod.snd e))⟩",
    "M31_second_edge_is_any_edge":
        "oneOcc_no_second_edge ⟨oneOcc.a, oneOcc.b, oneOcc.w⟩",
    "M32_one_occurrence_is_not_a_model":
        "oneOcc_bill (fun x => (quiver_irrefl_iff endS endT).mpr own_ends_noloop x)",
    "M33_one_occurrence_has_a_third_place":
        "oneOcc_no_third.elim fun x hx => match x, hx with "
        "| ((), false), hx => hx.1 rfl | ((), true), hx => hx.2 rfl",
    "M34_one_occurrence_has_a_second_edge":
        "oneOcc_no_second_edge.elim fun x hx => hx.elim fun y h => h.2 ((oneOcc_edge_iff x y).1 h.1)",
    "M35_a_third_place_is_forced":
        "oneOcc_no_third (third_not_forced oneOcc oneOcc_bill)",
    "M36_a_second_edge_is_forced":
        "oneOcc_no_second_edge (second_edge_not_forced oneOcc oneOcc_bill)",
    "M37_an_initial_object_with_a_second_edge":
        "bill_leaves_open.1.elim fun _ hP => hP.2.elim fun x hx => hx.elim fun y h => "
        "h.2 ((initial_edge_iff hP.1 x y).1 h.1)",
    "M38_the_bill_forces_equal_points":
        "Bool.noConfusion (show false = true from congrArg Prod.snd (ne_forced oneOcc oneOcc_bill))",
    "M39_embeds_without_the_bill":
        "Bool.noConfusion (show false = true from congrArg Prod.snd "
        "(beginning_embeds loop ⟨fun _ => (), rfl, rfl, fun _ _ _ => trivial⟩ (endS ()) (endT ()) rfl))",
    "M40_one_way_from_a_count_that_is_not_lowered":
        "(step_oneway (fun _ _ : Unit => True) (fun _ => 0) (fun _ _ _ => Nat.le_refl 0)).1 () trivial",
    "M41_step_carries_the_bill_without_strict_rise":
        "(step_carries_beginning (fun _ _ : Unit => True) (fun _ => 0) (fun _ _ _ => Nat.le_refl 0) () () trivial).1 () trivial",
    "M42_add_one_read_backwards":
        "absurd (succ_step_raises 1 0 rfl) (by decide)",
    "M43_add_one_lowers":
        "absurd (succ_step_raises 0 1 rfl) (by decide)",
    "M44_looping_step_without_a_loop":
        "loop_step_not_oneway.2 (fun _ h => h)",
    "M45_looping_step_strictly_raises":
        "Nat.lt_irrefl 0 (loop_step_not_oneway.1 () () trivial)",
}

WITNESS_HEADER = (
    "\n-- witness block\n"
    "namespace WitnessedDifference.Beginning\n"
    "open WitnessedDifference.PointedInitiality\n"
    "open WitnessedDifference.PointingFloor\n"
    "  (qRel endS endT glue quiver_token quiver_irrefl_iff own_ends_noloop)\n"
)
ERROR_LINE = re.compile(r"BeginningMutant\.lean:(\d+):\d+: error")
PLACEHOLDER_LINE = re.compile(
    r"BeginningMutant\.lean:(\d+):\d+: warning: declaration uses [`']sorry[`']")
THEOREM_NAME = re.compile(r"^theorem\s+([\w.]+)", re.M)


class BeginningMutationTableTests(unittest.TestCase):
    """Checks of the tables that need no Lean."""

    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")

    def test_every_mutant_has_a_witness_and_a_target(self):
        self.assertEqual(set(WITNESSES), set(MUTATIONS))
        self.assertEqual(set(COVERS), set(MUTATIONS))

    def test_every_mutation_site_occurs_once(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                self.assertNotEqual(old, new, label)

    def test_every_theorem_is_covered(self):
        names = THEOREM_NAME.findall(self.original)
        self.assertEqual(len(names), 35)
        self.assertEqual(set(COVERS.values()), set(names))

    def test_witnesses_use_the_covered_theorem(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                self.assertRegex(term, r"\b" + re.escape(COVERS[label]) + r"\b", label)

    def test_witnesses_name_no_placeholder(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                self.assertNotRegex(term, r"\bsorry\b|\badmit\b", label)


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class BeginningMutationTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.original = SOURCE.read_text(encoding="utf-8")
        cls.env = dict(os.environ)
        cls.env["LEAN_PATH"] = str(ROOT / ".lake/build/lib/lean")

    def test_original_compiles(self):
        result = self._compile(self.original)
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)

    def test_mutations_fail_to_compile(self):
        for label, (old, new) in MUTATIONS.items():
            with self.subTest(label=label):
                self.assertEqual(self.original.count(old), 1, label)
                result = self._compile(self.original.replace(old, new, 1))
                self.assertNotEqual(result.returncode, 0, label + " still compiles")

    def test_witnessed_mutants_are_false_statements(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                old, new = MUTATIONS[label]
                mutant = self.original.replace(old, new, 1)
                block_start = mutant.count("\n") + 2
                text = (mutant + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.Beginning\n")
                result = self._compile(text)
                out = result.stdout + result.stderr
                lines = [int(n) for n in ERROR_LINE.findall(out)]
                self.assertNotEqual(result.returncode, 0, label + " still compiles")
                self.assertTrue(lines, label + ": no located error\n" + out)
                self.assertLess(max(lines), block_start,
                                label + ": the witness does not refute the mutated "
                                "statement (inconclusive)\n" + out)
                late = [int(n) for n in PLACEHOLDER_LINE.findall(out)
                        if int(n) >= block_start]
                self.assertFalse(late, label + ": the witness uses a placeholder\n" + out)

    def test_witness_block_alone_is_rejected_on_the_original(self):
        """Control of the witness check: on the unmutated module every witness is an error
        inside the appended block, so the check above cannot pass by accident."""
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                block_start = self.original.count("\n") + 2
                text = (self.original + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.Beginning\n")
                result = self._compile(text)
                out = result.stdout + result.stderr
                lines = [int(n) for n in ERROR_LINE.findall(out)]
                self.assertNotEqual(result.returncode, 0, label + ": False from the original")
                self.assertTrue(lines and min(lines) >= block_start, label + "\n" + out)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "BeginningMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
