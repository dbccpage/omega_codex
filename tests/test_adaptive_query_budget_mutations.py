"""Statement mutations of AdaptiveQueryBudget that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports nothing beyond Lean core, so the mutants compile with plain
`lean` and no library build is needed first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/AdaptiveQueryBudget.lean"

MUTATIONS = {
    "M1_depth_ignores_ask_cost": [
        "  | .ask _ no yes => 1 + max (depth no) (depth yes)",
        "  | .ask _ no yes => max (depth no) (depth yes)"
    ],
    "M2_possible_budget_not_decremented": [
        "  | n + 1, s => done s || allowed.any (fun q =>\n      possible observe allowed done n (branch observe s q false) &&",
        "  | n + 1, s => done s || allowed.any (fun q =>\n      possible observe allowed done (n + 1) (branch observe s q false) &&"
    ],
    "M3_possible_or_instead_of_and": [
        "      possible observe allowed done n (branch observe s q false) &&\n      possible observe allowed done n (branch observe s q true))",
        "      possible observe allowed done n (branch observe s q false) ||\n      possible observe allowed done n (branch observe s q true))"
    ],
    "M4_main_theorem_strict_depth": [
        "      ∃ p, valid observe allowed done p s ∧ depth p ≤ n := by\n  induction n",
        "      ∃ p, valid observe allowed done p s ∧ depth p < n := by\n  induction n"
    ],
    "M5_branch_keeps_wrong_answer": [
        "  s.filter (fun w => observe q w == ans)",
        "  s.filter (fun w => observe q w != ans)"
    ],
    "M7_atMostOne_allows_two": [
        "def atMostOne {W : Type} (s : List W) : Bool := decide (s.length ≤ 1)",
        "def atMostOne {W : Type} (s : List W) : Bool := decide (s.length ≤ 2)"
    ],
    "M8_fixture_row_changed": [
        "  else if q = 1 then decide (w = 1)",
        "  else if q = 1 then decide (w = 3)"
    ],
    "M9_two_budget_to_one": [
        "    possible fixtureObserve [0, 1, 2] atMostOne 2 fixtureWorlds = true := by decide",
        "    possible fixtureObserve [0, 1, 2] atMostOne 1 fixtureWorlds = true := by decide"
    ],
    "M10_one_budget_to_two": [
        "    possible fixtureObserve [0, 1, 2] atMostOne 1 fixtureWorlds = false := by decide",
        "    possible fixtureObserve [0, 1, 2] atMostOne 2 fixtureWorlds = false := by decide"
    ],
    "M11_panel_bound_three": [
        "    (hlen : panel.length ≤ 2) : ¬ panelIdentifies panel := by",
        "    (hlen : panel.length ≤ 3) : ¬ panelIdentifies panel := by"
    ],
    "M12_empty_allowed_nonempty": [
        "    possible fixtureObserve [] atMostOne 4 fixtureWorlds = false := by decide",
        "    possible fixtureObserve [0, 1, 2] atMostOne 4 fixtureWorlds = false := by decide"
    ],
    "M13_restricted_allowed_full": [
        "    ∀ k, k ≤ 4 → possible fixtureObserve [1, 2] atMostOne k fixtureWorlds = false := by decide",
        "    ∀ k, k ≤ 4 → possible fixtureObserve [0, 1, 2] atMostOne k fixtureWorlds = false := by decide"
    ],
    "M6_leaf_identifies_wrong_conclusion": [
        "    w' = w := by\n  have hs",
        "    w' ≠ w := by\n  have hs"
    ],
    "M14_leaf_sound_done_false": [
        "    w ∈ leafBelief observe w p s ∧ done (leafBelief observe w p s) = true :=",
        "    w ∈ leafBelief observe w p s ∧ done (leafBelief observe w p s) = false :="
    ],
    "M15_adaptive_min_exclusion_depth2": [
        "    ¬ ∃ p, valid fixtureObserve [0, 1, 2] atMostOne p fixtureWorlds ∧ depth p ≤ 1 :=",
        "    ¬ ∃ p, valid fixtureObserve [0, 1, 2] atMostOne p fixtureWorlds ∧ depth p ≤ 2 :="
    ],
    "M16_rejected_budget_wrong_bound": [
        "    ¬ ∃ p, valid observe allowed done p s ∧ depth p ≤ n := by\n  intro hex",
        "    ¬ ∃ p, valid observe allowed done p s ∧ depth p ≤ n + 1 := by\n  intro hex"
    ],
    "M17_reaches_leaf_not_done": [
        "    done (leafBelief observe w p s) = true := by\n  induction p",
        "    done (leafBelief observe w p s) = false := by\n  induction p"
    ],
    "M18_panel_three_identifies_two": [
        "theorem panel_three_identifies : panelIdentifies [0, 1, 2] := by",
        "theorem panel_three_identifies : panelIdentifies [0, 1] := by"
    ],
    "M19_actual_world_drops_hw": [
        "(p : Plan Q) (s : List W) (hw : w ∈ s) : w ∈ leafBelief",
        "(p : Plan Q) (s : List W) : w ∈ leafBelief"
    ],
    "M20_fixed_three_only_two_queries": [
        "      (∀ a, a < 3 → fixtureObserve a x = fixtureObserve a y) → x = y := by",
        "      (∀ a, a < 2 → fixtureObserve a x = fixtureObserve a y) → x = y := by"
    ],
    "M21_pair_fails_drops_subset": [
        "(hsub : ∀ c, c ∈ panel → c = a ∨ c = b) : ¬ panelIdentifies panel := by",
        "(hsub : ∀ c, c ∈ panel → c = a ∨ c = b ∨ c = 2) : ¬ panelIdentifies panel := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class AdaptiveQueryBudgetMutationTests(unittest.TestCase):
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
            path = tmp / "AdaptiveQueryBudgetMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
