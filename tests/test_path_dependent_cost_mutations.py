"""Statement mutations of PathDependentCost that must fail to compile.

Each mutation changes one theorem statement, one definition, one table entry or one
fixture so that a stated fact becomes false. A mutation that still compiles means the
module did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module imports nothing, so the mutants compile
with plain `lean` .
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/PathDependentCost.lean"

MUTATIONS = {
    "M1_span_early_off_by_one": [
        "    edgeSum span step (n, false) [Move.commit, Move.grow] = (n : Int) := by\n",
        "    edgeSum span step (n, false) [Move.commit, Move.grow] = (n : Int) + 1 := by\n"
    ],
    "M2_span_commit_price_shifted": [
        "  | (n, _), .commit => (n : Int)\n",
        "  | (n, _), .commit => (n : Int) + 1\n"
    ],
    "M3_grow_adds_two": [
        "  | (n, c), .grow => (n + 1, c)\n",
        "  | (n, c), .grow => (n + 2, c)\n"
    ],
    "M4_loop_cost_three": [
        "theorem writes_loop_cost : edgeSum writes step (0, true) loop = 2 := by decide\n",
        "theorem writes_loop_cost : edgeSum writes step (0, true) loop = 3 := by decide\n"
    ],
    "M5_writes_budget_price_two": [
        "  | (n, _), .setBudget m => if m = n then 0 else 1\n",
        "  | (n, _), .setBudget m => if m = n then 0 else 2\n"
    ],
    "M6_anti_fixture_conclusion_flipped": [
        "      act (fun (s : Bool) (_ : Unit) => !s) false [()] ≠ false := by\n  refine ⟨fun _ _ _ _ _ => trivial",
        "      act (fun (s : Bool) (_ : Unit) => !s) false [()] = false := by\n  refine ⟨fun _ _ _ _ _ => trivial"
    ],
    "M7_natDiff_not_additive_claims_additive": [
        "theorem natDiff_not_additive :\n    ¬ NatAdditive",
        "theorem natDiff_not_additive :\n    NatAdditive"
    ],
    "M9_span_prices_order_equal": [
        "theorem span_prices_order (n : Nat) :\n    edgeSum span step (n, false) [Move.commit, Move.grow] ≠\n",
        "theorem span_prices_order (n : Nat) :\n    edgeSum span step (n, false) [Move.commit, Move.grow] =\n"
    ],
    "M10_additive_eq_edgeSum_shifted": [
        "    ∀ (d : List I) (s : S), c s d = edgeSum (fun s i => c s [i]) step s d := by\n",
        "    ∀ (d : List I) (s : S), c s d = edgeSum (fun s i => c s [i]) step s d + 1 := by\n"
    ],
    "M11_loop_does_not_return": [
        "theorem loop_returns : act step (0, true) loop = (0, true) := by decide\n",
        "theorem loop_returns : act step (0, true) loop = (1, true) := by decide\n"
    ],
    "M12_mono_fixture_move_nondecreasing": [
        "      act (fun (n : Nat) (_ : Unit) => (n + 1) % 2) 0 [()] ≠ 0 := by\n",
        "      act (fun (n : Nat) (_ : Unit) => (n + 1) % 2) 0 [()] = 0 := by\n"
    ],
    "M13_closed_walk_instance_wrong_value": [
        "    act (fun (n : Nat) (i : Nat) => n + i) 5 [0] = 5 :=\n",
        "    act (fun (n : Nat) (i : Nat) => n + i) 5 [0] = 6 :=\n"
    ],
    "M14_cell_instance_wrong_target": [
        "    [Ev.setLicense false, Ev.setBudget 1] :=\n",
        "    [Ev.setLicense false, Ev.setBudget 2] :=\n"
    ],
    "M15_closed_walk_drops_antisymmetry": [
        "    (anti : ∀ a b, le a b -> le b a -> a = b)\n",
        "    (anti : ∀ a b, le a b -> le b a -> True)\n"
    ],
    "M16_closed_walk_drops_monotone": [
        "    (mono : ∀ s i, le s (step s i))\n    (s : S) (p q : List I) (closed",
        "    (mono : ∀ s i, le s s)\n    (s : S) (p q : List I) (closed"
    ],
    "M17_natDiff_local_drops_second_inequality": [
        "    (h1 : P s ≤ P (act step s d)) (h2 : P (act step s d) ≤ P (act step (act step s d) e)) :\n",
        "    (h1 : P s ≤ P (act step s d)) (h2 : True) :\n"
    ],
    "M18_cannot_erase_wrong_cost_class": [
        "    ∀ m : List Ev, edgeSum writes step (0, true) m = 0 -> ¬ Cell (0, true) loop m := by\n",
        "    ∀ m : List Ev, edgeSum writes step (0, true) m = 2 -> ¬ Cell (0, true) loop m := by\n"
    ],
    "M19_cell_length_off_by_one": [
        "theorem cell_length (s0 : PS) (l m : List Ev) (h : Cell s0 l m) : l.length = m.length := by\n",
        "theorem cell_length (s0 : PS) (l m : List Ev) (h : Cell s0 l m) : l.length + 1 = m.length := by\n"
    ],
    "M20_cell_cost_shifted": [
        "    edgeSum writes step s0 l = edgeSum writes step s0 m := by\n",
        "    edgeSum writes step s0 l = edgeSum writes step s0 m + 1 := by\n"
    ],
    "M21_exact_agrees_shifted": [
        "    c s d = c s e := by\n  obtain",
        "    c s d = c s e + 1 := by\n  obtain"
    ],
    "M22_additive_def_ignores_state": [
        "  ∀ (s : S) (d e : List I), c s (d ++ e) = c s d + c (act step s d) e\n\n/-- Sum",
        "  ∀ (s : S) (d e : List I), c s (d ++ e) = c s d + c s e\n\n/-- Sum"
    ],
    "M23_trans_fixture_flipped": [
        "    (∀ s : Fin 3, s = s + 1 ∨ s + 1 = s + 1) ∧\n",
        "    (∀ s : Fin 3, s = s + 1) ∧\n"
    ],
    "M24_commute_fixture_flipped": [
        "    step (step (0, true) (Ev.setBudget 1)) (Ev.setBudget 0) ≠\n",
        "    step (step (0, true) (Ev.setBudget 1)) (Ev.setBudget 0) =\n"
    ],
    "M25_nonempty_not_erased_drops_nonempty": [
        "theorem nonempty_not_erased (s0 : PS) (l : List Ev) (hl : l ≠ []) :",
        "theorem nonempty_not_erased (s0 : PS) (l : List Ev) (hl : l = l) :"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PathDependentCostMutationTests(unittest.TestCase):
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
            path = tmp / "PathDependentCostMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
