"""Statement mutations of IdentificationUndo that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports TwoRelationChangeCost, so the mutants compile
with plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/IdentificationUndo.lean"

MUTATIONS = {
    "M1_criterion_needs_both_bare": [
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∨ Bare G v :=\n",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∧ Bare G v :=\n"
    ],
    "M2_criterion_only_left_bare": [
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u ∨ Bare G v :=\n",
        "    (huv : u ≠ v) : Undone G (G.identify u v) ↔ Bare G u :=\n"
    ],
    "M3_clearable_iff_not_bare": [
        "Leftover.holds .clearable G (G.identify u v) ↔ Bare G u ∨ Bare G v := by\n",
        "Leftover.holds .clearable G (G.identify u v) ↔ ¬ (Bare G u ∨ Bare G v) := by\n"
    ],
    "M4_uncleared_iff_bare": [
        "↔ ¬ (Bare G u ∨ Bare G v) := by\n",
        "↔ (Bare G u ∨ Bare G v) := by\n"
    ],
    "M5_between_fixture_without_assertion": [
        "def twoBetween : St := ⟨2, [⟨.r, 0, 1⟩]⟩\n",
        "def twoBetween : St := ⟨2, []⟩\n"
    ],
    "M6_two_empty_fixture_has_assertion": [
        "def twoEmpty : St := ⟨2, []⟩\n",
        "def twoEmpty : St := ⟨2, [⟨.r, 0, 1⟩]⟩\n"
    ],
    "M7_addition_leaves_size_plus_two": [
        "  | .nothingLeft, G, H => H.size = G.size + 1\n",
        "  | .nothingLeft, G, H => H.size = G.size + 2\n"
    ],
    "M8_removal_countermodel_is_wf": [
        "theorem removal_needs_wf :\n    ¬ (⟨0, [⟨.r, 0, 0⟩]⟩ : St).WF ∧\n",
        "theorem removal_needs_wf :\n    (⟨0, [⟨.r, 0, 0⟩]⟩ : St).WF ∧\n"
    ],
    "M9_bare_ignores_second_term": [
        "def Bare (G : St) (u : Nat) : Prop := ∀ a ∈ G.A, a.x ≠ u ∧ a.y ≠ u\n",
        "def Bare (G : St) (u : Nat) : Prop := ∀ a ∈ G.A, a.x ≠ u\n"
    ],
    "M10_undone_counts_change_from_start": [
        "def Undone (G H : St) : Prop := ∃ K, Step H K ∧ Renaming K G\n",
        "def Undone (G H : St) : Prop := ∃ K, Step G K ∧ Renaming K G\n"
    ],
    "M11_transposition_not_involution": [
        "def swp (a b x : Nat) : Nat := if x = a then b else if x = b then a else x\n",
        "def swp (a b x : Nat) : Nat := if x = a then b else if x = b then b else x\n"
    ],
    "M12_distinct_count_drops_by_two": [
        "    ∀ l : List Nat, u ∈ l → v ∈ l → ndist (l.map h) < ndist l\n",
        "    ∀ l : List Nat, u ∈ l → v ∈ l → ndist (l.map h) + 1 < ndist l\n"
    ],
    "M13_endpoints_drop_second_term": [
        "  | a :: l => a.x :: a.y :: ends l\n",
        "  | a :: l => a.x :: ends l\n"
    ],
    "M15_same_fixture_term_is_bare": [
        "      ¬ (Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0 ∨ Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0) := by\n",
        "      (Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0 ∨ Bare (⟨1, [⟨.r, 0, 0⟩]⟩ : St) 0) := by\n"
    ],
    "M18_exclusive_cl_un_clearable_twice": [
        "    ¬ (Leftover.holds .clearable G H ∧ Leftover.holds .uncleared G H) :=\n",
        "    ¬ (Leftover.holds .clearable G H ∧ Leftover.holds .clearable G H) :=\n"
    ],
    "M19_removal_is_uncleared": [
        "    ¬ Leftover.holds .nothingLeft G (G.remove a) ∧ ¬ Leftover.holds .uncleared G (G.remove a) :=\n",
        "    ¬ Leftover.holds .nothingLeft G (G.remove a) ∧ Leftover.holds .uncleared G (G.remove a) :=\n"
    ],
    "M16_removal_uncleared": [
        "    Leftover.holds .clearable G (G.remove a) := by\n",
        "    Leftover.holds .uncleared G (G.remove a) := by\n"
    ],
    "M17_exclusive_nl_cl_swapped": [
        "    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .clearable G H) :=\n",
        "    ¬ (Leftover.holds .nothingLeft G H ∧ Leftover.holds .nothingLeft G H) :=\n"
    ],
    "M14_exact_undo_one_side_only": [
        "    (h : Step (G.identify u v) G) : Bare G u ∨ Bare G v :=\n",
        "    (h : Step (G.identify u v) G) : Bare G u :=\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class IdentificationUndoMutationTests(unittest.TestCase):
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

    def _compile(self, text):
        tmp = Path(tempfile.mkdtemp())
        try:
            path = tmp / "IdentificationUndoMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
