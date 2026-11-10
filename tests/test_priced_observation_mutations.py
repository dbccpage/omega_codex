"""Statement mutations of PricedObservation that must fail to compile.

Each mutation changes a definition, a theorem statement or a decided fixture of the
GEN-WDP-47 slice (OBL-03) so that it becomes false. A mutation that still compiles means
the theorem did not carry the content it claims. Gated like the other real-Lean mutation
tests. The module has no imports.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/PricedObservation.lean"

# Independent boundary cases for the exported Bellman choices. A finite zero-cost
# problem still needs an action; resolved and infeasible rows must have none.
REGRESSION_FIXTURES = """
namespace OmegaCodex.PricedObservation.ChoiceRegression
def freeSplit : Instance 2 1 Nat Nat Nat where
  report := fun _ => 0
  question := fun x => x.val
  meas := fun _ x => x.val
  price := fun _ => 0
  den := 1
example : pick freeSplit (states 2) = some 0 := by decide
example : pick { freeSplit with question := fun _ => 0 } (states 2) = none := by decide
example : pick Witness.submittedInfeasible [0, 4] = none := by decide
end OmegaCodex.PricedObservation.ChoiceRegression
"""

MUTATIONS = {
    "M01_T1_hits_every_member_instead_of_some": [
        "Unresolved inst x y → ∃ i ∈ S, i ∈ separators inst x y := by",
        "Unresolved inst x y → ∀ i ∈ S, i ∈ separators inst x y := by",
    ],
    "M02_T2_bad_pair_one_instrument_confuses": [
        "  Unresolved inst x y ∧ ∀ i, inst.meas i x = inst.meas i y\n",
        "  Unresolved inst x y ∧ ∃ i, inst.meas i x = inst.meas i y\n",
    ],
    "M03_A8_cost_counts_duplicates": [
        "def cost (S : Suite k) : Nat := sumPrice inst (members S)",
        "def cost (S : Suite k) : Nat := sumPrice inst S",
    ],
    "M04_T3_option_without_split_guard": [
        "  if splits inst i C then\n    Cost.addNat",
        "  if true then\n    Cost.addNat",
    ],
    "M05_A6_best_case_children": [
        "    Cost.addNat (inst.price i) (maxList (C.map fun x => V (branch inst i C (inst.meas i x))))",
        "    Cost.addNat (inst.price i) (minList (C.map fun x => V (branch inst i C (inst.meas i x))))",
    ],
    "M06_leaf_correct_without_constant_answer": [
        "  | .leaf, C => QConst inst C\n",
        "  | .leaf, C => True\n",
    ],
    "M07_path_cost_free": [
        "  | .ask i f, x => inst.price i + pathCost (f (inst.meas i x)) x\n",
        "  | .ask i f, x => pathCost (f (inst.meas i x)) x\n",
    ],
    "M08_T4_bound_reversed": [
        "    V inst C ≤ .fin (wc inst t C) := by\n",
        "    .fin (wc inst t C) ≤ V inst C := by\n",
    ],
    "M09_T5_infinite_value_with_correct_tree": [
        "theorem V_eq_inf_iff (C : List (Fin n)) : V inst C = .inf ↔ ¬ ∃ t : Tree k M, Correct inst t C := by",
        "theorem V_eq_inf_iff (C : List (Fin n)) : V inst C = .inf ↔ ∃ t : Tree k M, Correct inst t C := by",
    ],
    "M10_T6_adaptive_above_fixed": [
        "theorem adaptiveOpt_le_fixedOpt : adaptiveOpt inst ≤ fixedOpt inst := by",
        "theorem adaptiveOpt_le_fixedOpt : fixedOpt inst ≤ adaptiveOpt inst := by",
    ],
    "M11_T7_feasible_with_bad_pair": [
        "    ((∃ S : Suite k, Sufficient inst S) ↔ ¬ ∃ x y : Fin n, BadPair inst x y) := by",
        "    ((∃ S : Suite k, Sufficient inst S) ↔ ∃ x y : Fin n, BadPair inst x y) := by",
    ],
    "M12_T0_rational_without_positive_denominator": [
        "    (hd₁ : 0 < inst.den) (hd₂ : 0 < den₂)\n",
        "    (hd₁ : 0 < inst.den) (hd₂ : True)\n",
    ],
    "M13_T0_argmin_without_positive_scale": [
        "theorem optimalSuite_scale (hc : 0 < c) (S : Suite k) :",
        "theorem optimalSuite_scale (hc : True) (S : Suite k) :",
    ],
    "M14_four_state_fixed_six": [
        "theorem fourState_fixed : fixedOpt fourState = .fin 7 := by decide",
        "theorem fourState_fixed : fixedOpt fourState = .fin 6 := by decide",
    ],
    "M15_four_state_adaptive_three": [
        "theorem fourState_adaptive : adaptiveOpt fourState = .fin 4 := by decide",
        "theorem fourState_adaptive : adaptiveOpt fourState = .fin 3 := by decide",
    ],
    "M16_four_state_asks_B_first": [
        "theorem fourState_first : pick fourState (states 4) = some 0 := by decide",
        "theorem fourState_first : pick fourState (states 4) = some 1 := by decide",
    ],
    "M17_fano_rounded_fractional_optimum": [
        "theorem fano_fixed : fixedOpt fano = .fin 3 := by decide",
        "theorem fano_fixed : fixedOpt fano = .fin 2 := by decide",
    ],
    "M18_submitted_pair_same_answer": [
        "theorem submitted_badPair : BadPair submittedInfeasible 0 4 := by",
        "theorem submitted_badPair : BadPair submittedInfeasible 0 1 := by",
    ],
    "M19_initial_price_ignores_free_report": [
        "def adaptiveOpt : Cost := maxList ((states n).map fun x => V inst (fiber inst x))",
        "def adaptiveOpt : Cost := V inst (states n)",
    ],
    "M20_choose_an_action_at_a_resolved_leaf": [
        "  if qconst inst C then none else\n",
        "  if false then none else\n",
    ],
    "M21_choose_an_action_when_infeasible": [
        "    if V inst C = .inf then none else\n",
        "    if False then none else\n",
    ],
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PricedObservationMutationTests(unittest.TestCase):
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
            path = tmp / "PricedObservationMutant.lean"
            path.write_text(text + REGRESSION_FIXTURES, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
