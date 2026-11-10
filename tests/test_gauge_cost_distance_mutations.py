"""Statement mutations of GaugeCostDistance that must fail to compile.

Each mutation replaces one exact substring that occurs exactly once: a definition
(the windowed sameness, the cost, the shift sum, the list of term sets), a theorem
statement (the exact minimum, the closed form on two terms, the bound on three
terms, parity, the rise after one change, the fewest criteria, raising, the
exchange, rewriting, the two additions) or a fixture (the two three-term tables,
the four-term witness, the window fixture, the exchange of two terms, the stray
loop). Every mutated statement is false, so a mutant that still compiles means the
theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests. The module imports WitnessedDifference.PairExcessCost and
WitnessedDifference.MarkedGaugeTransport, so the library must be built first; the
mutants themselves compile with plain `lean` on a temporary copy.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/GaugeCostDistance.lean"

MUTATIONS = {
    "M01_same3_window_one_too_wide": [
        "  G.n = H.n ∧ ∃ g : Nat → Int, ∀ x y, x < G.n → y < G.n →\n",
        "  G.n = H.n ∧ ∃ g : Nat → Int, ∀ x y, x < G.n + 1 → y < G.n + 1 →\n"
    ],
    "M02_shift_sum_wrong_sign": [
        "  gridSum G.n (fun x y => (excess G x y + (g x - g y)).natAbs)\n",
        "  gridSum G.n (fun x y => (excess G x y + (g x + g y)).natAbs)\n"
    ],
    "M03_minimum_without_term_count": [
        "    Cost3 G c ↔ (∃ g, c = G.n + shiftSum G g) ∧ ∀ g, c ≤ G.n + shiftSum G g := by\n",
        "    Cost3 G c ↔ (∃ g, c = shiftSum G g) ∧ ∀ g, c ≤ shiftSum G g := by\n"
    ],
    "M04_term_sets_half_listed": [
        "  | k + 1 => masks k ++ (masks k).map (fun S x => decide (x = k) || S x)\n",
        "  | k + 1 => masks k\n"
    ],
    "M05_two_terms_difference_not_sum": [
        "      (excess G 0 1 + excess G 1 0).natAbs) := by\n",
        "      (excess G 0 1 - excess G 1 0).natAbs) := by\n"
    ],
    "M06_three_terms_bound_too_high": [
        "    3 + (excess G 0 1 + excess G 1 2 + excess G 2 0).natAbs +\n",
        "    4 + (excess G 0 1 + excess G 1 2 + excess G 2 0).natAbs +\n"
    ],
    "M07_loops_and_two_way_fix_the_cost": [
        "    Cost3 triTwelve 12 ∧ Cost3 triSix 6 := by\n",
        "    Cost3 triTwelve 6 ∧ Cost3 triSix 6 := by\n"
    ],
    "M08_change_moves_cost_evenly": [
        "    (h' : Cost3 H c') : (c + c') % 2 = 1 := by\n",
        "    (h' : Cost3 H c') : (c + c') % 2 = 0 := by\n"
    ],
    "M09_fewest_step_no_rise": [
        "    (h : Cost3 G c) (h' : Cost3 H c') : c' ≤ c + 1 := by\n",
        "    (h : Cost3 G c) (h' : Cost3 H c') : c' ≤ c := by\n"
    ],
    "M10_added_term_rise_halved": [
        "      Cost3 (pairK k).addTerm (3 + 2 * k) := by\n",
        "      Cost3 (pairK k).addTerm (3 + k) := by\n"
    ],
    "M11_fewest_two_one_sign_only": [
        "      (0 ≤ excess G 0 1 ∧ 0 ≤ excess G 1 0) ∨ (excess G 0 1 ≤ 0 ∧ excess G 1 0 ≤ 0) := by\n",
        "      (0 ≤ excess G 0 1 ∧ 0 ≤ excess G 1 0) ∨ (excess G 0 1 ≤ 0 ∧ excess G 1 0 < 0) := by\n"
    ],
    "M12_four_witness_single_term_lowers": [
        "    (∀ x, x < 4 → phi fourWitness ≤ phi (raise fourWitness x)) ∧\n",
        "    (∀ x, x < 4 → phi (raise fourWitness x) < phi fourWitness) ∧\n"
    ],
    "M13_four_witness_pair_gain_three": [
        "    phi (raise (raise fourWitness 0) 3) + 2 = phi fourWitness ∧\n",
        "    phi (raise (raise fourWitness 0) 3) + 3 = phi fourWitness ∧\n"
    ],
    "M14_raise_wrong_sign": [
        "      excess G u v + (if u = x then (1 : Int) else 0) - (if v = x then (1 : Int) else 0) := by\n",
        "      excess G u v + (if u = x then (1 : Int) else 0) + (if v = x then (1 : Int) else 0) := by\n"
    ],
    "M15_exchange_keeps_excess": [
        "theorem excess_swap (G : St) (x y : Nat) : excess (swap G) x y = - excess G x y := by\n",
        "theorem excess_swap (G : St) (x y : Nat) : excess (swap G) x y = excess G x y := by\n"
    ],
    "M16_two_additions_on_three_terms": [
        "theorem two_additions_undo3 {G : St} (hn : G.n = 2) :\n",
        "theorem two_additions_undo3 {G : St} (hn : G.n = 3) :\n"
    ],
    "M17_generated_sameness_is_seed22": [
        "theorem gen3_iff_same3 {G H : St} (hG : G.WF) (hH : H.WF) : Gen3 G H ↔ Same3 G H := by\n",
        "theorem gen3_iff_same3 {G H : St} (hG : G.WF) (hH : H.WF) : Gen3 G H ↔ Same G H := by\n"
    ],
    "M18_unwindowed_same23_holds": [
        "      ¬ WdpBatch4.Same23 (excess (pairK 1)) (excess ⟨2, []⟩) := by\n",
        "      WdpBatch4.Same23 (excess (pairK 1)) (excess ⟨2, []⟩) := by\n"
    ],
    "M19_cost_definition_strict": [
        "  (∃ H, Same3 H G ∧ Reach empty H c) ∧ ∀ H k, Same3 H G → Reach empty H k → c ≤ k\n",
        "  (∃ H, Same3 H G ∧ Reach empty H c) ∧ ∀ H k, Same3 H G → Reach empty H k → c < k\n"
    ],
    "M20_one_change_no_rise_over_phi": [
        "    c' ≤ phi G + 1 := by\n",
        "    c' ≤ phi G := by\n"
    ],
    "M21_fewest_by_single_terms": [
        "      ∀ S : Nat → Bool, phi G ≤ phi (raiseTo G (fun x => if S x = true then 1 else 0) G.n) := by\n",
        "      ∀ x : Nat, phi G ≤ phi (raise G x) := by\n"
    ],
    "M22_rewriting_leaves_table_in_place": [
        "    (hx : x < G.n) (hy : y < G.n) : excess (rename G f) (f x) (f y) = excess G x y := by\n",
        "    (hx : x < G.n) (hy : y < G.n) : excess (rename G f) x y = excess G x y := by\n"
    ],
    "M23_flip_not_one_to_one": [
        "def flip01 (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 0 else x\n",
        "def flip01 (x : Nat) : Nat := if x = 0 then 1 else if x = 1 then 1 else x\n"
    ],
    "M24_stray_loop_made_well_formed": [
        "def strayLoop : St := ⟨0, [⟨.r, 0, 0⟩]⟩\n",
        "def strayLoop : St := ⟨1, [⟨.r, 0, 0⟩]⟩\n"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GaugeCostDistanceMutationTests(unittest.TestCase):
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
            path = tmp / "GaugeCostDistanceMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
