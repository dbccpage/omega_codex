"""Statement mutations of FeedbackRecordReach that must fail to compile.

Each mutation changes one theorem statement, one fixture or one hypothesis so that a stated
fact becomes false. Gated like the other real-Lean mutation tests; the mutants compile with
plain `lean` against the built library (`LEAN_PATH=.lake/build/lib/lean`).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/FeedbackRecordReach.lean"

MUTATIONS = {
    "M1_one_way_direction_swapped": [
        "theorem one_way16 : Reach16 oneTerm16 ara16 1 ∧",
        "theorem one_way16 : Reach16 ara16 oneTerm16 1 ∧"
    ],
    "M2_ara_mass_zero": [
        "theorem ara16_mass : ara16.mass = 1 := by decide",
        "theorem ara16_mass : ara16.mass = 0 := by decide"
    ],
    "M3_oneTerm_mass_one": [
        "theorem oneTerm16_mass : oneTerm16.mass = 0 := by decide",
        "theorem oneTerm16_mass : oneTerm16.mass = 1 := by decide"
    ],
    "M4_no_run_both_ways": [
        "theorem no_run_ara16_to_oneTerm16 : ∀ k, ¬ Reach16 ara16 oneTerm16 k := by",
        "theorem no_run_ara16_to_oneTerm16 : ∀ k, ¬ Reach16 oneTerm16 ara16 k := by"
    ],
    "M5_has_term_criterion_wrong_direction": [
        "    (∃ k, Reach ara16.st oneTerm16.st k) ∧ ∀ k, ¬ Reach16 ara16 oneTerm16 k := by",
        "    (∃ k, Reach ara16.st oneTerm16.st k) ∧ ∀ k, ¬ Reach16 oneTerm16 ara16 k := by"
    ],
    "M15_assert_cycle_one_change": [
        "    Reach16 ⟨⟨n, a :: t⟩, L⟩ ⟨⟨n, a :: t⟩, L⟩ 2 := by",
        "    Reach16 ⟨⟨n, a :: t⟩, L⟩ ⟨⟨n, a :: t⟩, L⟩ 1 := by"
    ],
    "M16_unbounded_term_off_by_one": [
        "    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j) :=\n"
        "  reach16_trans (cycles16 (cycle2_term hn) k) r",
        "    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j + 1) :=\n"
        "  reach16_trans (cycles16 (cycle2_term hn) k) r"
    ],
    "M17_return_to_empty_without_term": [
        "theorem no_return_to_empty16 {s : RSt} (hn : 0 < s.st.n) : ∀ k, ¬ Reach16 s empty16 k := by",
        "theorem no_return_to_empty16 {s : RSt} : ∀ k, ¬ Reach16 s empty16 k := by"
    ],
    "M6_term_cycle_without_term": [
        "theorem cycle2_term {s : RSt} (hn : 0 < s.st.n) : Reach16 s s 2 := by",
        "theorem cycle2_term {s : RSt} : Reach16 s s 2 := by"
    ],
    "M7_empty_cycles_allowed": [
        "theorem no_cycle_at_empty16 : ∀ k, 0 < k → ¬ Reach16 empty16 empty16 k := by",
        "theorem no_cycle_at_empty16 : ∀ k, ¬ Reach16 empty16 empty16 k := by"
    ],
    "M8_add_remove_is_cycle": [
        "theorem add_remove_ne16 (s : RSt) (a : Atom) : (s.addAssertion a).remove a ≠ s := by",
        "theorem add_remove_ne16 (s : RSt) (a : Atom) : (s.addAssertion a).remove a = s := by"
    ],
    "M9_cycles_odd_length": [
        "theorem cycles16 {s : RSt} (h : Reach16 s s 2) : ∀ k, Reach16 s s (2 * k)\n",
        "theorem cycles16 {s : RSt} (h : Reach16 s s 2) : ∀ k, Reach16 s s (2 * k + 1)\n"
    ],
    "M10_unbounded_assert_off_by_one": [
        "    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j) :=\n"
        "  reach16_trans (cycles16 (cycle2_of_assertion h) k) r",
        "    (r : Reach16 s t j) (k : Nat) : Reach16 s t (2 * k + j + 1) :=\n"
        "  reach16_trans (cycles16 (cycle2_of_assertion h) k) r"
    ],
    "M11_ninth_results_direction": [
        "    (∃ k, Reach16 empty16 (ofSt g) k) ↔ ∃ k, Reach empty g k := by",
        "    (∃ k, Reach16 empty16 (ofSt g) k) ↔ ∃ k, Reach g empty k := by"
    ],
    "M12_nonwf_route_returns": [
        "(RSt.addTerm ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩).identify 0 1 ≠ ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩ := by",
        "(RSt.addTerm ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩).identify 0 1 = ⟨⟨1, [⟨.r, 1, 1⟩]⟩, []⟩ := by"
    ],
    "M13_record_off_terms": [
        "    (hl : ∀ p ∈ L, p.1 < n ∧ p.2 < n) :",
        "    (hl : ∀ p ∈ L, p.1 < n + 1 ∧ p.2 < n + 1) :"
    ],
    "M14_ara_add_wrong_atom": [
        "theorem oneTerm16_add : oneTerm16.addAssertion ⟨.r, 0, 0⟩ = ara16 := by decide",
        "theorem oneTerm16_add : oneTerm16.addAssertion ⟨.s, 0, 0⟩ = ara16 := by decide"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class FeedbackRecordReachMutationTests(unittest.TestCase):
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
            path = tmp / "FeedbackRecordReachMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
