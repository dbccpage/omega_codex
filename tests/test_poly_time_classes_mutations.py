"""Statement mutations of Computation.PolyTimeClasses that must fail to compile.

Each mutation changes a definition, a declared law, a theorem statement, a hypothesis or a
fixture so that the statement becomes false or loses a hypothesis it needs. A mutation that still
compiles means the theorem did not carry the content it claims. Gated like the other real-Lean
mutation tests. The module imports Computation.Rewriting, resolved through LEAN_PATH, so the
library build must exist first.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/Computation/PolyTimeClasses.lean"
MUTATION_TIMEOUT = int(os.environ.get("OMEGA_MUTATION_TIMEOUT", "600"))

MUTATIONS = {
    "M1_two_pow_claimed_polynomial": [
        "theorem two_pow_not_polyBounded : ¬ PolyBounded TwoPow := by",
        "theorem two_pow_not_polyBounded : PolyBounded TwoPow := by"
    ],
    "M2_comp_cost_law_exponential": [
        "  comp_cost : ∀ q p x, (run (comp q p) x).2 ≤\n    κ * ((run p x).2",
        "  comp_cost : ∀ q p x, (run (comp q p) x).2 ≤\n    2 ^ ((run p x).2"
    ],
    "M3_p_transport_round_trip_dropped": [
        "    (hgf : ∀ x, M.out g (M.out f x) = x) {L L' : Word → Prop}\n    (hL' : ∀ w, L' w ↔ L (M.out g w)) : InP M L ↔ InP M L' := by",
        "    (hgf : True) {L L' : Word → Prop}\n    (hL' : ∀ w, L' w ↔ L (M.out g w)) : InP M L ↔ InP M L' := by"
    ],
    "M4_np_transport_round_trip_dropped": [
        "    (hgf : ∀ x, M.out g (M.out f x) = x) {L L' : Word → Prop}\n    (hL' : ∀ w, L' w ↔ L (M.out g w)) : NP M pair L ↔ NP M pair L' := by",
        "    (hgf : True) {L L' : Word → Prop}\n    (hL' : ∀ w, L' w ↔ L (M.out g w)) : NP M pair L ↔ NP M pair L' := by"
    ],
    "M5_branching_bound_dropped": [
        "theorem choice_replay_iff_branching_reach {b : Nat} (hb : ∀ s, (succs s).length ≤ b) (acc",
        "theorem choice_replay_iff_branching_reach {b : Nat} (hb : True) (acc"
    ],
    "M6_certificate_length_strict": [
        "    (∃ cert : List (Nat × Nat), cert.length ≤ t ∧ check RL a b cert = true) ↔\n      ReachLe (inRules RL) t a b := by",
        "    (∃ cert : List (Nat × Nat), cert.length < t ∧ check RL a b cert = true) ↔\n      ReachLe (inRules RL) t a b := by"
    ],
    "M7_step_length_without_rhs_growth": [
        "    {w w' : List α} (h : Step (inRules RL) w w') : w'.length ≤ w.length + c := by",
        "    {w w' : List α} (h : Step (inRules RL) w w') : w'.length ≤ w.length := by"
    ],
    "M8_np_witness_bound_strict": [
        "    ∀ x, L x ↔ ∃ y, y.length ≤ c * (x.length + 1) ^ k ∧ V (pair x y)",
        "    ∀ x, L x ↔ ∃ y, y.length < c * (x.length + 1) ^ k ∧ V (pair x y)"
    ],
    "M9_check_work_linear": [
        "      (L + 3 * c + RL.length + 3) * ((a.length + b.length + t + 1) ^ 2) := by",
        "      (L + 3 * c + RL.length + 3) * ((a.length + b.length + t + 1) ^ 1) := by"
    ],
    "M10_round_trip_countermodel_flipped": [
        "      (∀ w, L' w ↔ L (minModel.out g w)) ∧ InP minModel L' ∧ ¬ InP minModel L := by",
        "      (∀ w, L' w ↔ L (minModel.out g w)) ∧ InP minModel L' ∧ InP minModel L := by"
    ],
    "M11_branching_countermodel_three_choices": [
        "      ¬ ∃ cs : List (Fin 2), cs.length ≤ 1 ∧",
        "      ¬ ∃ cs : List (Fin 3), cs.length ≤ 1 ∧"
    ],
    "M12_projection_countermodel_flipped": [
        "    InP minModel (fun x => x = [true]) ∧ ¬ NP minModel (fun _ y => y) (fun x => x = [true]) := by",
        "    InP minModel (fun x => x = [true]) ∧ NP minModel (fun _ y => y) (fun x => x = [true]) := by"
    ],
    "M13_intermediate_length_no_steps": [
        "    w.length ≤ a.length + t * c := by\n  have h1",
        "    w.length ≤ a.length := by\n  have h1"
    ],
    "M14_parity_in_gen_linear": [
        "theorem polyBounded_without_gen_linear : PolyBounded Parity ∧ ¬ Gen Linear Parity := by",
        "theorem polyBounded_without_gen_linear : PolyBounded Parity ∧ Gen Linear Parity := by"
    ],
    "M15_p_sub_np_pairing_forgets_x": [
        "    (hL : InP M L) : NP M pair L := by",
        "    (hL : InP M L) : NP M (fun _ y => y) L := by"
    ],
    "M16_np_preimage_polynomiality_dropped": [
        "    (hh : PolyProg M h) : NP M pair (fun w => L (M.out h w)) := by",
        "    (hh : True) : NP M pair (fun w => L (M.out h w)) := by"
    ],
    "M17_guard_law_without_length_check": [
        "    if y.length ≤ c * (x.length + 1) ^ k then M.out e (pair x y) else []\n  guard_poly",
        "    M.out e (pair x y)\n  guard_poly"
    ],
    "M18_decides_one_direction": [
        "  ∀ w, L w ↔ M.out e w = [true]",
        "  ∀ w, L w → M.out e w = [true]"
    ],
    "M19_domination_replaced_by_closure": [
        "theorem polyBounded_iff_dominated (f : Budget) : PolyBounded f ↔ Dominated Linear f := by",
        "theorem polyBounded_iff_dominated (f : Budget) : PolyBounded f ↔ Gen Linear f := by"
    ],
    "M20_min_model_other_language": [
        "theorem minModel_not_inP : ¬ InP minModel (fun x => x ≠ [true]) := by",
        "theorem minModel_not_inP : ¬ InP minModel (fun x => x = [true]) := by"
    ],
    "M21_np_round_trip_countermodel_flipped": [
        "      (∀ w, L' w ↔ L (synModel.out g w)) ∧ NP synModel tpair L' ∧ ¬ NP synModel tpair L := by",
        "      (∀ w, L' w ↔ L (synModel.out g w)) ∧ NP synModel tpair L' ∧ NP synModel tpair L := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class PolyTimeClassesMutationTests(unittest.TestCase):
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
            path = tmp / "PolyTimeClassesMutant.lean"
            path.write_text(text, encoding="utf-8")
            try:
                return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                      capture_output=True, text=True, encoding="utf-8",
                                      timeout=MUTATION_TIMEOUT)
            except subprocess.TimeoutExpired:
                # A timeout is INCONCLUSIVE: it fails the test and is never counted as a killed mutant.
                raise AssertionError(f"INCONCLUSIVE: Lean did not finish within {MUTATION_TIMEOUT} s")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
