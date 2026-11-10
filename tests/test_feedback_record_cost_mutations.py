"""Statement mutations of FeedbackRecordCost that must fail to compile.

Each mutation changes one theorem statement, one definition or one fixture so that a stated
fact becomes false. A mutation that still compiles means the module did not carry the content
it claims. Gated like the other real-Lean mutation tests. The module imports
TwoRelationChangeCost (and through it PairExcessCost), so the mutants compile with plain
`lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FeedbackRecordCost.lean"

MUTATIONS = {
    "M1_potential_counts_record_once": [
        "def potential (s : RSt) : Nat := s.st.size + 2 * s.L.length\n",
        "def potential (s : RSt) : Nat := s.st.size + s.L.length\n"
    ],
    "M2_leftOne_potential_two": [
        "theorem leftOne_potential : leftOne.potential = 3 := by decide\n",
        "theorem leftOne_potential : leftOne.potential = 2 := by decide\n"
    ],
    "M3_ara16_potential_three": [
        "theorem ara16_potential : ara16.potential = 2 := by decide\n",
        "theorem ara16_potential : ara16.potential = 3 := by decide\n"
    ],
    "M4_ara16_minimum_three": [
        "    IsMin (Reach16 empty16 ara16) 2 ∧\n",
        "    IsMin (Reach16 empty16 ara16) 3 ∧\n"
    ],
    "M5_leftOne_size_two": [
        "    leftOne.st.size = 1 ∧ IsMin (Reach16 empty16 leftOne) 3 ∧\n",
        "    leftOne.st.size = 2 ∧ IsMin (Reach16 empty16 leftOne) 3 ∧\n"
    ],
    "M6_fewest_changes_off_by_one": [
        "theorem fewest_changes16 {g : RSt} (hw : g.WF) : IsMin (Reach16 empty16 g) g.potential :=\n",
        "theorem fewest_changes16 {g : RSt} (hw : g.WF) : IsMin (Reach16 empty16 g) (g.potential + 1) :=\n"
    ],
    "M7_remove_admit_other_same_relation": [
        "    ¬ Alike ((s.remove a).admitLeftover a.q.other a.x a.y) s := by\n",
        "    ¬ Alike ((s.remove a).admitLeftover a.q a.x a.y) s := by\n"
    ],
    "M8_potential_step_stays_put": [
        "    t.potential = s.potential + 1 ∨ t.potential + 1 = s.potential := by\n  rcases step16_rise_or_fall",
        "    t.potential = s.potential + 1 ∨ t.potential = s.potential := by\n  rcases step16_rise_or_fall"
    ],
    "M9_shortest_run_falls_once": [
        "    (hk : k = g.potential) : d = 0 := by\n",
        "    (hk : k = g.potential) : d = 1 := by\n"
    ],
    "M10_admission_does_not_lower_record": [
        "  ⟨s.st.add ⟨q, x, y⟩, del (x, y) s.L⟩\n",
        "  ⟨s.st.add ⟨q, x, y⟩, s.L⟩\n"
    ],
    "M11_removal_does_not_record": [
        "def remove (s : RSt) (a : Atom) : RSt := ⟨s.st.remove a, (a.x, a.y) :: s.L⟩\n",
        "def remove (s : RSt) (a : Atom) : RSt := ⟨s.st.remove a, s.L⟩\n"
    ],
    "M12_swap_leaves_assertions": [
        "def swap (s : RSt) : RSt := ⟨⟨s.st.n, s.st.A.map Atom.partner⟩, s.L⟩\n",
        "def swap (s : RSt) : RSt := ⟨⟨s.st.n, s.st.A⟩, s.L⟩\n"
    ],
    "M13_mass_forgets_record": [
        "def mass (s : RSt) : Nat := s.st.A.length + s.L.length\n",
        "def mass (s : RSt) : Nat := s.st.A.length\n"
    ],
    "M14_size_is_cost_off_by_one": [
        "    IsMin (Reach16 empty16 s) s.st.size ↔ s.L = [] := by\n",
        "    IsMin (Reach16 empty16 s) (s.st.size + 1) ↔ s.L = [] := by\n"
    ],
    "M15_ara16_runs_odd": [
        "theorem ara16_even_runs : ∀ k, Reach16 empty16 ara16 k → k % 2 = 0 := by\n",
        "theorem ara16_even_runs : ∀ k, Reach16 empty16 ara16 k → k % 2 = 1 := by\n"
    ],
    "M16_admission_without_recorded_pair": [
        "  | admitLeftover (s : RSt) (q : Rel) (x y : Nat) (h : (x, y) ∈ s.L) :\n"
        "      Step16 s (s.admitLeftover q x y)\n",
        "  | admitLeftover (s : RSt) (q : Rel) (x y : Nat) (h : True) :\n"
        "      Step16 s (s.admitLeftover q x y)\n"
    ],
    "M18_swap_is_identity_breaks_nontriviality": [
        "theorem ara16_swap_ne : ara16.swap ≠ ara16 := by decide\n",
        "theorem ara16_swap_ne : ara16.swap = ara16 := by decide\n"
    ],
    "M19_remove_admit_same_into_other": [
        "    Alike ((s.remove a).admitLeftover a.q a.x a.y) s := by\n",
        "    Alike ((s.remove a).admitLeftover a.q.other a.x a.y) s := by\n"
    ],
    "M20_direct_after_compares_with_start_addition": [
        "      ((s.remove a).addAssertion ⟨a.q.other, a.x, a.y⟩) := by\n  intro hal\n  have h1",
        "      (s.addAssertion ⟨a.q.other, a.x, a.y⟩) := by\n  intro hal\n  have h1"
    ],
    "M21_membership_fixture_with_member": [
        "    ∃ (s : RSt) (a : Atom), a ∉ s.st.A ∧\n",
        "    ∃ (s : RSt) (a : Atom), a ∈ s.st.A ∧\n"
    ],
    "M22_nonwf_assertion_record_nonempty": [
        "(⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).L = [] ∧",
        "(⟨⟨0, [⟨.r, 0, 0⟩]⟩, []⟩ : RSt).L = [(0, 0)] ∧"
    ],
    "M17_exchange_changes_mass": [
        "    Reach16 empty16 g.swap k ∧ g.swap.potential = g.potential ∧ g.swap.mass = g.mass ∧\n",
        "    Reach16 empty16 g.swap k ∧ g.swap.potential = g.potential ∧ g.swap.mass = g.mass + 1 ∧\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FeedbackRecordCostMutationTests(unittest.TestCase):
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
            path = tmp / "FeedbackRecordCostMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
