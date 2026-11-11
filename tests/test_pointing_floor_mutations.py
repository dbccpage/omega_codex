"""Statement mutations of PointingFloor that must fail to compile.

Each mutation changes a definition or a theorem statement so that a statement of the module
becomes false. A mutation that still compiles means the theorem did not carry the content it
claims. The unmutated source is compiled first as a control: without it a broken build would
reject every mutant. Gated like the other real-Lean mutation tests. The module imports
NineReadings and PointedInitiality, so the library build must exist under
.lake/build/lib/lean.

Two kinds of evidence. A nonzero return code shows only that the mutant does not compile,
not why: a mutant that drops a hypothesis also breaks the proof that uses it. So every
mutant also has a WITNESSES entry. The test appends to the mutant one `example : False`
that applies the mutated theorem itself to a concrete counterexample (the one-point
carrier, the two Booleans, a constant partner map, a one-occurrence quiver). The mutated
theorem enters the environment even though its proof fails, so the example type-checks
only if the mutated statement elaborates as written and the named instance refutes it. The
test then requires every error of the mutant to lie before the appended block, and rejects
a witness that is or uses a placeholder (no `sorry` warning at or after the block).

Variants that are deliberately absent because the changed statement is still true:
- exchanging the two disjuncts of half_of_quiver (a disjunction is symmetric);
- changing half_reverse_iff alone (every false variant found also breaks half_of_quiver,
  which M24 and M33 cover);
- dropping the involution law from half_a (the theorem never had it);
- changing half_law_allows_reflexive to another involution with a fixed point;
- pointing oLoop the other way round is a different fixture, not a mutant of a statement.
"""
import os
import re
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PointingFloor.lean"

MUTATIONS = {
    "M1_edge_reversed": [
        "def edge {X : Type} (a b : X) : X → X → Prop := fun x y => x = a ∧ y = b\n",
        "def edge {X : Type} (a b : X) : X → X → Prop := fun x y => x = b ∧ y = a\n",
    ],
    "M2_least_without_the_edge": [
        "theorem edge_least {X : Type} (r : X → X → Prop) (a b : X) (h : r a b) :\n",
        "theorem edge_least {X : Type} (r : X → X → Prop) (a b : X) :\n",
    ],
    "M3_edge_irreflexive_iff_equal": [
        "theorem edge_irrefl_iff {X : Type} (a b : X) : Irrefl (edge a b) ↔ a ≠ b :=\n",
        "theorem edge_irrefl_iff {X : Type} (a b : X) : Irrefl (edge a b) ↔ a = b :=\n",
    ],
    "M4_edge_runs_back_iff_distinct": [
        "theorem edge_oneway_iff {X : Type} (a b : X) : ¬ edge a b b a ↔ a ≠ b :=\n",
        "theorem edge_oneway_iff {X : Type} (a b : X) : edge a b b a ↔ a ≠ b :=\n",
    ],
    "M5_irreflexive_iff_a_loop_map": [
        "    Irrefl r ↔ ¬ ∃ f : Unit → X, ∀ u v : Unit, r (f u) (f v) :=\n",
        "    Irrefl r ↔ ∃ f : Unit → X, ∀ u v : Unit, r (f u) (f v) :=\n",
    ],
    "M6_pointing_without_single_edge": [
        "    (hs : ∀ x y, r x y → x = a ∧ y = b) (a' b' : X) (h : r a' b') : a' = a ∧ b' = b :=\n",
        "    (a' b' : X) (h : r a' b') : a' = a ∧ b' = b :=\n",
    ],
    "M7_one_way_without_negation": [
        "def OneWay (S : Setting) : Prop := S.r S.a S.b ∧ ¬ S.r S.b S.a\n",
        "def OneWay (S : Setting) : Prop := S.r S.a S.b ∧ S.r S.b S.a\n",
    ],
    "M8_reading_a_iff_equal": [
        "theorem rebuild_a_iff (X : Type) (a b : X) : A (rebuild X a b) ↔ a ≠ b :=\n",
        "theorem rebuild_a_iff (X : Type) (a b : X) : A (rebuild X a b) ↔ a = b :=\n",
    ],
    "M9_one_way_iff_equal": [
        "theorem rebuild_oneway_iff (X : Type) (a b : X) : OneWay (rebuild X a b) ↔ a ≠ b :=\n",
        "theorem rebuild_oneway_iff (X : Type) (a b : X) : OneWay (rebuild X a b) ↔ a = b :=\n",
    ],
    "M10_loop_relation_points_at_zero": [
        "def loopR : Fin 2 → Fin 2 → Prop := fun _ y => y = 1\n",
        "def loopR : Fin 2 → Fin 2 → Prop := fun _ y => y = 0\n",
    ],
    "M11_loop_fixture_has_reading_a": [
        "theorem oLoop_not_a : ¬ A oLoop := fun h => h.2 (1 : Fin 2) rfl\n",
        "theorem oLoop_not_a : A oLoop := fun h => h.2 (1 : Fin 2) rfl\n",
    ],
    "M12_two_point_edge_runs_back": [
        "theorem d2_no_back : ¬ d2r 1 0 := by decide\n",
        "theorem d2_no_back : d2r 1 0 := by decide\n",
    ],
    "M13_padoa_pair_both_irreflexive": [
        "    (W oLoop ∧ D oLoop ∧ OneWay oLoop ∧ ¬ A oLoop) ∧\n",
        "    (W oLoop ∧ D oLoop ∧ OneWay oLoop ∧ A oLoop) ∧\n",
    ],
    "M14_relations_agree_on_the_diagonal": [
        "theorem k5_padoa_off_diagonal : ∀ x y : Fin 2, x ≠ y → (loopR x y ↔ d2r x y) := by\n",
        "theorem k5_padoa_off_diagonal : ∀ x y : Fin 2, (loopR x y ↔ d2r x y) := by\n",
    ],
    "M15_path_with_a_loop": [
        "def pathR : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)\n",
        "def pathR : Fin 3 → Fin 3 → Prop := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 1)\n",
    ],
    "M16_no_edge_from_the_middle": [
        "theorem path_no_edge_from_two : ∀ k : Fin 3, ¬ pathR 2 k := by decide\n",
        "theorem path_no_edge_from_two : ∀ k : Fin 3, ¬ pathR 1 k := by decide\n",
    ],
    "M17_no_edge_into_the_middle": [
        "theorem path_no_edge_into_zero : ∀ k : Fin 3, ¬ pathR k 0 := by decide\n",
        "theorem path_no_edge_into_zero : ∀ k : Fin 3, ¬ pathR k 1 := by decide\n",
    ],
    "M18_no_morphism_to_the_same_pointing": [
        "    ¬ Nonempty (Hom path01 path12) ∧ ¬ Nonempty (Hom path12 path01) := by\n",
        "    ¬ Nonempty (Hom path01 path01) ∧ ¬ Nonempty (Hom path12 path01) := by\n",
    ],
    "M19_token_runs_backwards": [
        "theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (s o) (t o) :=\n",
        "theorem quiver_token {Oc V : Type} (s t : Oc → V) (o : Oc) : qRel s t (t o) (s o) :=\n",
    ],
    "M20_irreflexive_iff_some_occurrence_is_no_loop": [
        "    Irrefl (qRel s t) ↔ ∀ o, s o ≠ t o :=\n",
        "    Irrefl (qRel s t) ↔ ∃ o, s o ≠ t o :=\n",
    ],
    "M21_shared_ends": [
        "def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, true)\n",
        "def endT {Oc : Type} (o : Oc) : Oc × Bool := (o, false)\n",
    ],
    "M22_related_ends_carry_equal_bits": [
        "    ∀ x y : Oc × Bool, qRel endS endT x y → x.2 ≠ y.2 := by\n",
        "    ∀ x y : Oc × Bool, qRel endS endT x y → x.2 = y.2 := by\n",
    ],
    "M23_one_token_is_not_one_way": [
        "    A (ownEndsSetting Oc o) ∧ OneWay (ownEndsSetting Oc o) := by\n",
        "    A (ownEndsSetting Oc o) ∧ ¬ OneWay (ownEndsSetting Oc o) := by\n",
    ],
    "M24_gluing_exchanges_the_ends": [
        "def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (t p.1) (s p.1)\n",
        "def glue {Oc V : Type} (s t : Oc → V) (p : Oc × Bool) : V := cond p.2 (s p.1) (t p.1)\n",
    ],
    "M25_irreflexive_iff_gluing_joins": [
        "    Irrefl (qRel s t) ↔ ∀ o, glue s t (endS o) ≠ glue s t (endT o) :=\n",
        "    Irrefl (qRel s t) ↔ ∀ o, glue s t (endS o) = glue s t (endT o) :=\n",
    ],
    "M26_deck_is_the_identity": [
        "def deck {Oc : Type} (p : Oc × Bool) : Oc × Bool := (p.1, !p.2)\n",
        "def deck {Oc : Type} (p : Oc × Bool) : Oc × Bool := (p.1, p.2)\n",
    ],
    "M27_negation_fixes_a_bit": [
        "theorem not_ne_self : ∀ u : Bool, (!u) ≠ u := by decide\n",
        "theorem not_ne_self : ∀ u : Bool, (!u) = u := by decide\n",
    ],
    "M28_symmetric_without_involution": [
        "theorem half_symm {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :\n",
        "theorem half_symm {H V : Type} (i : H → H) (v : H → V) :\n",
    ],
    "M29_never_one_way_without_involution": [
        "theorem half_never_oneway {H V : Type} (i : H → H) (v : H → V) (hinv : ∀ h, i (i h) = h) :\n",
        "theorem half_never_oneway {H V : Type} (i : H → H) (v : H → V) :\n",
    ],
    "M30_irreflexive_iff_halves_differ": [
        "    Irrefl (hRel i v) ↔ ∀ h, v h ≠ v (i h) :=\n",
        "    Irrefl (hRel i v) ↔ ∀ h, h ≠ i h :=\n",
    ],
    "M31_irreflexive_iff_some_half_moves": [
        "    Irrefl (hRel i (fun h => h)) ↔ ∀ h, i h ≠ h :=\n",
        "    Irrefl (hRel i (fun h => h)) ↔ ∃ h, i h ≠ h :=\n",
    ],
    "M32_reading_a_without_fixed_point_freeness": [
        "theorem half_a (H : Type) (i : H → H) (h : H) (hf : ∀ k, i k ≠ k) : A (halfSetting H i h) :=\n",
        "theorem half_a (H : Type) (i : H → H) (h : H) : A (halfSetting H i h) :=\n",
    ],
    "M33_half_relation_keeps_the_direction": [
        "    hRel deck (glue s t) x y ↔ qRel s t x y ∨ qRel s t y x := by\n",
        "    hRel deck (glue s t) x y ↔ qRel s t x y := by\n",
    ],
    "M34_reversed_quiver_has_the_same_relation": [
        "    qRel t s x y ↔ qRel s t y x :=\n",
        "    qRel t s x y ↔ qRel s t x y :=\n",
    ],
    "M35_reversed_fixture_also_relates": [
        "theorem fwd_rev_quiver_differ : qRel fwdS fwdT false true ∧ ¬ qRel fwdT fwdS false true :=\n",
        "theorem fwd_rev_quiver_differ : qRel fwdS fwdT false true ∧ qRel fwdT fwdS false true :=\n",
    ],
    "M36_direction_recovered_from_halves": [
        "    ¬ (∀ x y, qRel fwdS fwdT x y ↔ qRel fwdT fwdS x y) :=\n",
        "    (∀ x y, qRel fwdS fwdT x y ↔ qRel fwdT fwdS x y) :=\n",
    ],
    "M37_fixture_with_a_loop": [
        "def fwdT : Unit → Bool := fun _ => true\n",
        "def fwdT : Unit → Bool := fun _ => false\n",
    ],
}

# Counterexamples, checked inside the mutant against the mutated theorem itself.
WITNESSES = {
    "M1_edge_reversed":
        "absurd (edge_holds false true).1 (by decide)",
    "M2_least_without_the_edge":
        "edge_least (fun _ _ : Unit => False) () () () () ⟨rfl, rfl⟩",
    "M3_edge_irreflexive_iff_equal":
        "(edge_irrefl_iff () ()).2 rfl () ⟨rfl, rfl⟩",
    "M4_edge_runs_back_iff_distinct":
        "absurd ((edge_oneway_iff false true).2 (by decide)).1 (by decide)",
    "M5_irreflexive_iff_a_loop_map":
        "((irrefl_iff_no_loop_map (fun _ _ : Unit => False)).1 (fun _ h => h)).elim (fun _ hf => hf () ())",
    "M6_pointing_without_single_edge":
        "absurd (pointing_of_single_edge (fun _ _ : Bool => True) false false true true trivial).1 (by decide)",
    "M7_one_way_without_negation":
        "absurd (show (0 : Fin 2) = 1 from oLoop_oneway.2) (by decide)",
    "M8_reading_a_iff_equal":
        "((rebuild_a_iff Unit () ()).2 rfl).2 () ⟨rfl, rfl⟩",
    "M9_one_way_iff_equal":
        "((rebuild_oneway_iff Unit () ()).2 rfl).2 ⟨rfl, rfl⟩",
    "M10_loop_relation_points_at_zero":
        "absurd (show (1 : Fin 2) = 0 from oLoop_oneway.1) (by decide)",
    "M11_loop_fixture_has_reading_a":
        "oLoop_not_a.2 (1 : Fin 2) rfl",
    "M12_two_point_edge_runs_back":
        "absurd d2_no_back (by decide)",
    "M13_padoa_pair_both_irreflexive":
        "k5_padoa.1.2.2.2.2 (1 : Fin 2) rfl",
    "M14_relations_agree_on_the_diagonal":
        "absurd ((k5_padoa_off_diagonal 1 1).1 rfl) (by decide)",
    "M15_path_with_a_loop":
        "path_irrefl 1 (Or.inr ⟨rfl, rfl⟩)",
    "M16_no_edge_from_the_middle":
        "path_no_edge_from_two 2 (Or.inr ⟨rfl, rfl⟩)",
    "M17_no_edge_into_the_middle":
        "path_no_edge_into_zero 0 (Or.inl ⟨rfl, rfl⟩)",
    "M18_no_morphism_to_the_same_pointing":
        "k2_padoa.2.2.2.1 ⟨⟨fun x => x, rfl, rfl, fun _ _ h => h⟩⟩",
    "M19_token_runs_backwards":
        "match quiver_token (fun _ : Unit => false) (fun _ => true) () with | ⟨_, hs, _⟩ => Bool.noConfusion (show false = true from hs)",
    "M20_irreflexive_iff_some_occurrence_is_no_loop":
        "(quiver_irrefl_iff (fun b : Bool => b) (fun _ => true)).2 ⟨false, by decide⟩ true ⟨true, rfl, rfl⟩",
    "M21_shared_ends":
        "own_ends_noloop () rfl",
    "M22_related_ends_carry_equal_bits":
        "absurd (own_ends_bit_readout (endS ()) (endT ()) (quiver_token endS endT ())) (by decide)",
    "M23_one_token_is_not_one_way":
        "(own_ends_a_o Unit ()).2 ⟨quiver_token endS endT (), fun h => h.elim fun _ ho => Bool.noConfusion (show false = true from congrArg Prod.snd ho.1)⟩",
    "M24_gluing_exchanges_the_ends":
        "match (quiver_is_glued (fun _ : Unit => false) (fun _ => true) false true).1 ⟨(), rfl, rfl⟩ with | ⟨_, _, ⟨_, hu, _⟩, hx, _⟩ => by subst hu; exact Bool.noConfusion (show true = false from hx)",
    "M25_irreflexive_iff_gluing_joins":
        "(irrefl_iff_glue_separates (fun _ : Unit => ()) (fun _ => ())).2 (fun _ => rfl) () ⟨(), rfl, rfl⟩",
    "M26_deck_is_the_identity":
        "deck_fixed_point_free ((), false) rfl",
    "M27_negation_fixes_a_bit":
        "absurd (not_ne_self false) (by decide)",
    "M28_symmetric_without_involution":
        "match half_symm (fun _ : Bool => true) (fun b => b) false true ⟨false, rfl, rfl⟩ with | ⟨_, _, h2⟩ => Bool.noConfusion (show true = false from h2)",
    "M29_never_one_way_without_involution":
        "half_never_oneway (fun _ : Bool => true) (fun b => b) ⟨false, true, ⟨false, rfl, rfl⟩, fun ⟨_, _, h2⟩ => Bool.noConfusion (show true = false from h2)⟩",
    "M30_irreflexive_iff_halves_differ":
        "(half_irrefl_iff not (fun _ : Bool => ())).2 (fun h => by cases h <;> decide) () ⟨false, rfl, rfl⟩",
    "M31_irreflexive_iff_some_half_moves":
        "(half_self_irrefl_iff (fun _ : Bool => true)).2 ⟨false, by decide⟩ true ⟨true, rfl, rfl⟩",
    "M32_reading_a_without_fixed_point_freeness":
        "(half_a Unit (fun k => k) ()).2 () ⟨(), rfl, rfl⟩",
    "M33_half_relation_keeps_the_direction":
        "match (half_of_quiver (fun _ : Unit => false) (fun _ => true) true false).1 ⟨((), true), rfl, rfl⟩ with | ⟨_, hs, _⟩ => Bool.noConfusion (show false = true from hs)",
    "M34_reversed_quiver_has_the_same_relation":
        "match (quiver_reverse_iff (fun _ : Unit => false) (fun _ => true) false true).2 ⟨(), rfl, rfl⟩ with | ⟨_, hs, _⟩ => Bool.noConfusion (show true = false from hs)",
    "M35_reversed_fixture_also_relates":
        "fwd_rev_quiver_differ.2.elim fun _ ho => Bool.noConfusion (show true = false from ho.1)",
    "M36_direction_recovered_from_halves":
        "((direction_not_recovered.2 false true).1 ⟨(), rfl, rfl⟩).elim fun _ ho => Bool.noConfusion (show true = false from ho.1)",
    "M37_fixture_with_a_loop":
        "fwd_rev_quiver_differ.1.elim fun _ ho => Bool.noConfusion (show false = true from ho.2)",
}

WITNESS_HEADER = (
    "\n-- witness block\n"
    "namespace WitnessedDifference.PointingFloor\n"
    "open WitnessedDifference.NineReadings\n"
    "open WitnessedDifference.PointedInitiality (PtdRel Hom)\n"
)
ERROR_LINE = re.compile(r"PointingFloorMutant\.lean:(\d+):\d+: error")
PLACEHOLDER_LINE = re.compile(
    r"PointingFloorMutant\.lean:(\d+):\d+: warning: declaration uses [`']sorry[`']")



@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PointingFloorMutationTests(unittest.TestCase):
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
                        "\nend WitnessedDifference.PointingFloor\n")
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
            path = tmp / "PointingFloorMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
