"""Statement mutations of ReportGroundedImprovement that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports ProfilePreorderAndGenerator, resolved through LEAN_PATH, so the
library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ReportGroundedImprovement.lean"

MUTATIONS = {
    "M1_collision_irrefl_trivialised": [
        "theorem report_collision {S : Type} (report : S → Nat) (gt : S → S → Prop)\n    (hirr : ∀ a, ¬ gt a a) (htrans",
        "theorem report_collision {S : Type} (report : S → Nat) (gt : S → S → Prop)\n    (hirr : ∀ a, gt a a → True) (htrans"
    ],
    "M2_bound_grounding_trivialised": [
        "    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n)\n    (f : Nat → S) :\n    ¬ ∀ k, k < n →",
        "    (hg : True) (n : Nat) (hrep : ∀ s, report s < n)\n    (f : Nat → S) :\n    ¬ ∀ k, k < n →"
    ],
    "M3_bound_transitivity_trivialised": [
        "theorem finite_carrier_bound {S : Type} (report : S → Nat) (gt : S → S → Prop)\n    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → gt a c)\n",
        "theorem finite_carrier_bound {S : Type} (report : S → Nat) (gt : S → S → Prop)\n    (hirr : ∀ a, ¬ gt a a) (htrans : ∀ a b c, gt a b → gt b c → True)\n"
    ],
    "M4_bound_carrier_one_too_small": [
        "    ¬ ∀ k, k < n → gt (f (k + 1)) (f k) := by\n  intro hall\n  have hle",
        "    ¬ ∀ k, k < n - 1 → gt (f (k + 1)) (f k) := by\n  intro hall\n  have hle"
    ],
    "M5_bound_reports_not_below_n": [
        "    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n)\n    (f : Nat → S) :\n    ¬ ∀ k, k < n →",
        "    (hg : Grounded report gt) (n : Nat) (hrep : ∀ s, report s < n + 1)\n    (f : Nat → S) :\n    ¬ ∀ k, k < n →"
    ],
    "M6_budget_horizon_off_by_one": [
        "    ¬ ∀ k, k < B 0 + 1 → gt (f (k + 1)) (f k) := by\n  intro hall\n  have key",
        "    ¬ ∀ k, k < B 0 → gt (f (k + 1)) (f k) := by\n  intro hall\n  have key"
    ],
    "M7_budget_horizon_drops_charge": [
        "    (hcharge : ∀ k, gt (f (k + 1)) (f k) → B (k + 1) < B k) :\n    ¬ ∀ k, k < B 0 + 1",
        "    (hcharge : ∀ k, gt (f (k + 1)) (f k) → B (k + 1) ≤ B k) :\n    ¬ ∀ k, k < B 0 + 1"
    ],
    "M8_charged_horizon_range_minus_one": [
        "    ¬ ∀ k, k < min n (B 0 + 1) → gt (f (k + 1)) (f k) := by\n  intro hall\n  rcases",
        "    ¬ ∀ k, k < min n (B 0 + 1) - 1 → gt (f (k + 1)) (f k) := by\n  intro hall\n  rcases"
    ],
    "M9_sharp_missing_hypothesis": [
        "theorem finite_carrier_bound_sharp (n : Nat) (hn : 1 ≤ n) :",
        "theorem finite_carrier_bound_sharp (n : Nat) :"
    ],
    "M10_cap_dom_not_strict": [
        "def capDom (m a b : Nat) : Prop := capReport m b < capReport m a",
        "def capDom (m a b : Nat) : Prop := capReport m b ≤ capReport m a"
    ],
    "M11_sharp_instance_bad_budget": [
        "(∀ k, capDom 3 (k + 1) k → (3 - (k + 1)) < 3 - k) ∧\n    (∀ k, k + 1 < min 10 (3 + 1)",
        "(∀ k, capDom 3 (k + 1) k → (3 - (k + 1)) < 3 - k) ∧\n    (∀ k, k + 1 < min 10 (5 + 1)"
    ],
    "M12_carrier_instance_min_literal": [
        "    min 4 (10 + 1) = 4 :=",
        "    min 4 (10 + 1) = 5 :="
    ],
    "M13_grounding_necessary_grounded": [
        "    ¬ Grounded (fun _ : Nat => 0) (fun y x : Nat => x < y) := by",
        "    Grounded (fun _ : Nat => 0) (fun y x : Nat => x < y) := by"
    ],
    "M14_charged_sharp_h3_off_by_one": [
        "    (h3 : m + 1 = min n (c + 1)) :",
        "    (h3 : m + 2 = min n (c + 1)) :"
    ],
    "M15_exists_form_strict_bound": [
        "    ∃ k, k < n ∧ ¬ gt (f (k + 1)) (f k) := by\n  by_cases",
        "    ∃ k, k + 1 < n ∧ ¬ gt (f (k + 1)) (f k) := by\n  by_cases"
    ],
    "M16_chain_dominates_non_strict_range": [
        "    ∀ j, j ≤ m → ∀ i, i < j → gt (f j) (f i) := by",
        "    ∀ j, j ≤ m + 1 → ∀ i, i < j → gt (f j) (f i) := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class ReportGroundedImprovementMutationTests(unittest.TestCase):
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
            path = tmp / "ReportGroundedImprovementMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
