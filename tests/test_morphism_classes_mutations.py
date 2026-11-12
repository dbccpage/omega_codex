"""Statement mutations of MorphismClasses that must fail to compile.

Each mutation changes a definition or a theorem statement so that a statement of the module
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. The unmutated source is compiled first as a control: without it a broken build would
reject every mutant. Gated like the other real-Lean mutation tests. The module imports
PointedInitiality, so the library build must exist under .lake/build/lib/lean.

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile,
not why: a mutant that drops a hypothesis also breaks the proof that uses it. So every
mutant also has a WITNESSES entry. The test appends to the mutant one `example : False`
that applies the mutated theorem itself to a concrete counterexample (the one-point object
with a loop, the candidates D2, S2 and FULL2, the single edge on three points, a named
class). The mutated theorem enters the environment even though its proof fails, so the
example type-checks only if the mutated statement elaborates as written and the named
instance refutes it. The test then requires every error of the mutant to lie before the
appended block, and rejects a witness that is or uses a placeholder.

Variants that are deliberately absent because the changed statement is still true, or
because no short witness was found:
- dropping the copy component from Doubled, or asking the two inclusions to differ at every
  point (both leave two_copies_not_unique true);
- dropping the asserted pair from FULL2_initial_P_NE or S2_initial_P_NE_irrefl (the module
  already states them without it);
- reading the NE flag of MClass.Cond as E, and dropping Irrefl from InitialSecondary: each
  makes a classification statement false, but the refutation needs a hand-built initiality
  proof under the mutated definition, which is not a short witness.
"""
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/MorphismClasses.lean"

MUTATIONS = {
    "M1_points_condition_reads_one_point": [
        "  f a0 = a ∧ f b0 = b\n",
        "  f a0 = a\n",
    ],
    "M2_injective_is_vacuous": [
        "  ∀ x y, f x = f y → x = y\n",
        "  ∀ x y, f x = f y → f x = f y\n",
    ],
    "M3_surjective_hits_one_point": [
        "  ∀ z : α, ∃ x, f x = z\n",
        "  ∃ z : α, ∃ x, f x = z\n",
    ],
    "M4_injective_without_separation": [
        "theorem injective_of_ne {α : Type} (f : Bool → α) (h : f false ≠ f true) :\n",
        "theorem injective_of_ne {α : Type} (f : Bool → α) :\n",
    ],
    "M5_full_relation_has_no_loop": [
        "theorem D2_irrefl : Irrefl D2 :=",
        "theorem D2_irrefl : Irrefl FULL2 :=",
    ],
    "M6_distinct_endpoints_without_irreflexivity": [
        "theorem irrefl_witness_ne {α : Type} {r : α → α → Prop} (hi : Irrefl r)\n",
        "theorem irrefl_witness_ne {α : Type} {r : α → α → Prop}\n",
    ],
    "M7_pointed_map_from_a_diagonal_candidate": [
        "theorem two_element_pointed_map_unique {α : Type} (a b : α) (a0 b0 : Bool) (hne : a0 ≠ b0) :\n",
        "theorem two_element_pointed_map_unique {α : Type} (a b : α) (a0 b0 : Bool) :\n",
    ],
    "M8_edge_map_without_asserted_pair": [
        "theorem D2_initial_P_E {α : Type} (r : α → α → Prop) (a b : α) (h : r a b) :\n",
        "theorem D2_initial_P_E {α : Type} (r : α → α → Prop) (a b : α) :\n",
    ],
    "M9_one_edge_candidate_initial_for_non_edges": [
        "    ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesNonEdges FULL2 r f) ∧\n",
        "    ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesNonEdges D2 r f) ∧\n",
    ],
    "M10_no_surjection_onto_two_points": [
        "    Full (Fin 3) 0 0 ∧ ∀ f : Bool → Fin 3, ¬ Surjective f := by\n",
        "    Full (Fin 2) 0 0 ∧ ∀ f : Bool → Fin 2, ¬ Surjective f := by\n",
    ],
    "M11_doubled_forgets_the_candidate": [
        "  fun p q => p.2 = q.2 ∧ r0 p.1 q.1\n",
        "  fun p q => p.2 = q.2\n",
    ],
    "M12_extra_edge_not_required": [
        "    (hextra : ∃ x y, (x, y) ≠ (a0, b0) ∧ r0 x y) (f : Bool → Bool)\n",
        "    (f : Bool → Bool)\n",
    ],
    "M13_non_edge_not_required": [
        "theorem non_edge_not_into_point (r0 : Bool → Bool → Prop) (hn : ∃ x y, ¬ r0 x y)\n",
        "theorem non_edge_not_into_point (r0 : Bool → Bool → Prop)\n",
    ],
    "M14_pointed_map_injective_without_irreflexivity": [
        "theorem pointed_map_injective_of_irrefl {α : Type} {r : α → α → Prop} (hi : Irrefl r)\n",
        "theorem pointed_map_injective_of_irrefl {α : Type} {r : α → α → Prop}\n",
    ],
    "M15_points_and_injective_without_irreflexivity": [
        "theorem two_element_initial_P_I_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)\n",
        "theorem two_element_initial_P_I_irrefl {α : Type} (r : α → α → Prop)\n",
    ],
    "M16_symmetric_candidate_without_irreflexivity": [
        "theorem S2_initial_P_NE_irrefl {α : Type} (r : α → α → Prop) (hi : Irrefl r)\n",
        "theorem S2_initial_P_NE_irrefl {α : Type} (r : α → α → Prop)\n",
    ],
    "M17_symmetric_candidate_has_no_edge_map_to_itself": [
        "    ¬ PreservesEdges S2 D2 f := by\n",
        "    ¬ PreservesEdges S2 S2 f := by\n",
    ],
    "M18_one_edge_candidate_has_no_non_edge_map_to_itself": [
        "    ¬ PreservesNonEdges D2 S2 f := by\n",
        "    ¬ PreservesNonEdges D2 D2 f := by\n",
    ],
    "M19_three_point_object_with_a_loop": [
        "def ThreeChain : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 1\n",
        "def ThreeChain : Fin 3 → Fin 3 → Prop := fun x y => x = 0 ∧ y = 0\n",
    ],
    "M20_doubled_irreflexive_without_irreflexive_candidate": [
        "theorem two_irrefl_copies_not_unique (r0 : Bool → Bool → Prop) (hi : Irrefl r0)\n",
        "theorem two_irrefl_copies_not_unique (r0 : Bool → Bool → Prop)\n",
    ],
    "M21_points_class_initial_iff_diagonal": [
        "    classP.InitialPrimary r0 a0 b0 ↔ a0 ≠ b0 := by\n",
        "    classP.InitialPrimary r0 a0 b0 ↔ a0 = b0 := by\n",
    ],
    "M22_edge_class_initial_without_single_edge": [
        "    classPE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y → x = a0 ∧ y = b0) := by\n",
        "    classPE.InitialPrimary r0 a0 b0 ↔ a0 ≠ b0 := by\n",
    ],
    "M23_non_edge_class_initial_without_fullness": [
        "    classPNE.InitialPrimary r0 a0 b0 ↔ (a0 ≠ b0 ∧ ∀ x y, r0 x y) := by\n",
        "    classPNE.InitialPrimary r0 a0 b0 ↔ a0 ≠ b0 := by\n",
    ],
    "M24_edge_class_never_initial": [
        "    ¬ classPENE.InitialPrimary r0 a0 b0 := by\n",
        "    ¬ classPE.InitialPrimary r0 a0 b0 := by\n",
    ],
    "M25_primary_classification_allows_injective": [
        "    C.AdmitsPrimary ↔ (C.P = true ∧ C.I = false ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true)) := by\n",
        "    C.AdmitsPrimary ↔ (C.P = true ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true)) := by\n",
    ],
    "M26_primary_list_with_a_fourth_class": [
        "    C.AdmitsPrimary ↔ (C = classP ∨ C = classPE ∨ C = classPNE) := by\n",
        "    C.AdmitsPrimary ↔ (C = classP ∨ C = classPE ∨ C = classPNE ∨ C = classPI) := by\n",
    ],
    "M27_secondary_classification_allows_surjective": [
        "    C.AdmitsSecondary ↔ (C.P = true ∧ C.S = false ∧ ¬ (C.E = true ∧ C.NE = true)) := by\n",
        "    C.AdmitsSecondary ↔ (C.P = true ∧ ¬ (C.E = true ∧ C.NE = true)) := by\n",
    ],
    "M28_secondary_list_missing_a_class": [
        "      (C = classP ∨ C = classPE ∨ C = classPNE ∨ C = classPI ∨ C = classPEI ∨ C = classPNEI) := by\n",
        "      (C = classP ∨ C = classPE ∨ C = classPNE ∨ C = classPI ∨ C = classPEI) := by\n",
    ],
    "M29_bridge_cell_with_the_symmetric_candidate": [
        "        ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesEdges D2 r f) ∧\n",
        "        ∃ f : Bool → α, (PreservesPoints f false true a b ∧ PreservesEdges S2 r f) ∧\n",
    ],
    "M30_bridge_negative_cell_with_the_oriented_candidate": [
        "      ∀ f : Bool → Bool, PreservesPoints f false true false true → ¬ PreservesEdges S2 D2 f := by\n",
        "      ∀ f : Bool → Bool, PreservesPoints f false true false true → ¬ PreservesEdges D2 D2 f := by\n",
    ],
}

# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    "M1_points_condition_reads_one_point":
        "diagonal_candidate_not_pointed_into_D2 false (fun _ => false) rfl",
    "M2_injective_is_vacuous":
        "no_injection_into_point.2 (fun _ => ()) (fun _ _ h => h)",
    "M3_surjective_hits_one_point":
        "no_surjection_onto_three.2 (fun _ => 0) ⟨0, false, rfl⟩",
    "M4_injective_without_separation":
        "Bool.noConfusion (injective_of_ne (fun _ : Bool => ()) false true rfl)",
    "M5_full_relation_has_no_loop":
        "D2_irrefl false trivial",
    "M6_distinct_endpoints_without_irreflexivity":
        "irrefl_witness_ne (r := fun _ _ : Unit => True) (a := ()) (b := ()) trivial rfl",
    "M7_pointed_map_from_a_diagonal_candidate":
        "match two_element_pointed_map_unique false true false false with | ⟨_, hf, _⟩ => Bool.noConfusion (hf.1.symm.trans hf.2)",
    "M8_edge_map_without_asserted_pair":
        "match D2_initial_P_E (fun _ _ : Unit => False) () () with | ⟨_, hf, _⟩ => hf.2 false true ⟨rfl, rfl⟩",
    "M9_one_edge_candidate_initial_for_non_edges":
        "match FULL2_initial_P_NE (fun _ _ : Unit => True) () () with | ⟨_, hf, _⟩ => hf.2 false false (fun h => Bool.noConfusion h.2) trivial",
    "M10_no_surjection_onto_two_points":
        "no_surjection_onto_three.2 (fun b => cond b 1 0) (by decide)",
    "M11_doubled_forgets_the_candidate":
        "match two_copies_not_unique D2 false true ⟨rfl, rfl⟩ with | ⟨_, _, _, _, _, _, hn1, _⟩ => hn1 false false (fun h => Bool.noConfusion h.2) rfl",
    "M12_extra_edge_not_required":
        "extra_edge_not_into_D2 D2 false true (by decide) (fun b => b) ⟨rfl, rfl⟩ (fun _ _ h => h)",
    "M13_non_edge_not_required":
        "non_edge_not_into_point FULL2 (fun _ => ()) (fun _ _ hn _ => hn trivial)",
    "M14_pointed_map_injective_without_irreflexivity":
        "Bool.noConfusion (pointed_map_injective_of_irrefl (r := fun _ _ : Unit => True) (a := ()) (b := ()) trivial false true (by decide) (fun _ => ()) ⟨rfl, rfl⟩ false true rfl)",
    "M15_points_and_injective_without_irreflexivity":
        "match two_element_initial_P_I_irrefl (fun _ _ : Unit => True) () () trivial false true (by decide) with | ⟨_, hf, _⟩ => Bool.noConfusion (hf.2 false true rfl)",
    "M16_symmetric_candidate_without_irreflexivity":
        "match S2_initial_P_NE_irrefl (fun _ _ : Unit => True) () () with | ⟨_, hf, _⟩ => hf.2 false false (fun h => h.elim (fun k => Bool.noConfusion k.2) (fun k => Bool.noConfusion k.1)) trivial",
    "M17_symmetric_candidate_has_no_edge_map_to_itself":
        "S2_not_P_E_into_D2 (fun b => b) ⟨rfl, rfl⟩ (fun _ _ h => h)",
    "M18_one_edge_candidate_has_no_non_edge_map_to_itself":
        "D2_not_P_NE_into_S2 (fun b => b) ⟨rfl, rfl⟩ (fun _ _ h => h)",
    "M19_three_point_object_with_a_loop":
        "no_surjection_onto_three_irrefl.1 0 ⟨rfl, rfl⟩",
    "M20_doubled_irreflexive_without_irreflexive_candidate":
        "(two_irrefl_copies_not_unique FULL2 false false trivial).1 (false, false) ⟨rfl, trivial⟩",
    "M21_points_class_initial_iff_diagonal":
        "match (initial_P_iff D2 false false).2 rfl Bool D2 false true ⟨rfl, rfl⟩ with | ⟨_, hf, _⟩ => Bool.noConfusion ((hf.1 rfl).1.symm.trans (hf.1 rfl).2)",
    "M22_edge_class_initial_without_single_edge":
        "match (initial_P_E_iff FULL2 false true).2 (by decide) Bool D2 false true ⟨rfl, rfl⟩ with | ⟨_, hf, _⟩ => Bool.noConfusion ((hf.2.1 rfl false false trivial).1.symm.trans (hf.2.1 rfl false false trivial).2)",
    "M23_non_edge_class_initial_without_fullness":
        "match (@initial_P_NE_iff D2 (fun x y => inferInstanceAs (Decidable (x = false ∧ y = true))) false true).2 (by decide) Unit (Full Unit) () () trivial with | ⟨_, hf, _⟩ => hf.2.2.1 rfl false false (fun h => Bool.noConfusion h.2) trivial",
    "M24_edge_class_never_initial":
        "not_initial_P_E_NE D2 false true ((initial_P_E_iff D2 false true).2 ⟨by decide, fun _ _ h => h⟩)",
    "M25_primary_classification_allows_injective":
        "match (admits_primary_iff classPI).2 ⟨rfl, rfl, fun h => Bool.noConfusion h.1⟩ with | ⟨_, _, _, _, hinit⟩ => match hinit Unit (Full Unit) () () trivial with | ⟨_, hf, _⟩ => Bool.noConfusion (hf.2.2.2.1 rfl false true rfl)",
    "M26_primary_list_with_a_fourth_class":
        "match (admits_primary_exactly classPI).2 (Or.inr (Or.inr (Or.inr rfl))) with | ⟨_, _, _, _, hinit⟩ => match hinit Unit (Full Unit) () () trivial with | ⟨_, hf, _⟩ => Bool.noConfusion (hf.2.2.2.1 rfl false true rfl)",
    "M27_secondary_classification_allows_surjective":
        "match (admits_secondary_iff ⟨true, false, false, false, true⟩).2 ⟨rfl, fun h => Bool.noConfusion h.1⟩ with | ⟨_, _, _, _, _, hinit⟩ => match hinit (Fin 3) ThreeChain no_surjection_onto_three_irrefl.1 0 1 ⟨rfl, rfl⟩ with | ⟨f, hf, _⟩ => no_surjection_onto_three.2 f (hf.2.2.2.2 rfl)",
    "M28_secondary_list_missing_a_class":
        "absurd ((admits_secondary_exactly classPNEI).1 ((admits_secondary_iff classPNEI).2 ⟨rfl, rfl, fun h => Bool.noConfusion h.1⟩)) (by decide)",
    "M29_bridge_cell_with_the_symmetric_candidate":
        "match d2_initial_iff_P_E_cell.1 PointedInitiality.d2_initial Bool D2 false true ⟨rfl, rfl⟩ with | ⟨f, hf, _⟩ => S2_not_P_E_into_D2 f hf.1 hf.2",
    "M30_bridge_negative_cell_with_the_oriented_candidate":
        "s2_no_hom_iff_P_E_cell.1 PointedInitiality.s2_no_hom_to_d2 (fun x => x) ⟨rfl, rfl⟩ (fun _ _ h => h)",
}

WITNESS_HEADER = (
    "\n-- witness block\n"
    "namespace WitnessedDifference.MorphismClasses\n"
    "open WitnessedDifference.PointedInitiality (D2 S2 Irrefl)\n"
)
ERROR_LINE = re.compile(r"MorphismClassesMutant\.lean:(\d+):\d+: error")
PLACEHOLDER_LINE = re.compile(
    r"MorphismClassesMutant\.lean:(\d+):\d+: warning: declaration uses [`']sorry[`']")



@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class MorphismClassesMutationTests(unittest.TestCase):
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

    def test_every_mutant_has_a_witness(self):
        self.assertEqual(set(WITNESSES), set(MUTATIONS))

    def test_witnessed_mutants_are_false_statements(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                old, new = MUTATIONS[label]
                mutant = self.original.replace(old, new, 1)
                block_start = mutant.count("\n") + 2
                text = (mutant + WITNESS_HEADER + "example : False :=\n  " + term +
                        "\nend WitnessedDifference.MorphismClasses\n")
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

    def test_witnesses_name_no_placeholder(self):
        for label, term in WITNESSES.items():
            with self.subTest(label=label):
                self.assertNotRegex(term, r"\bsorry\b|\badmit\b", label)

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "MorphismClassesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
