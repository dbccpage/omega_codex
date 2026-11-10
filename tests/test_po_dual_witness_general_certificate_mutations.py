"""Statement mutations of DualWitness.GeneralCertificate that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports Omega modules, so `LEAN_PATH` must point at `.lake/build/lib/lean`
with the DualWitness modules built.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/DualWitness/GeneralCertificate.lean"

MUTATIONS = {
    "M1_box_hypothesis_weakened": [
        "theorem mul_le_weight_mul_natAbs (y r : Int) (w : Nat) (h : Int.natAbs y <= w) :\n",
        "theorem mul_le_weight_mul_natAbs (y r : Int) (w : Nat) (h : Int.natAbs y <= w + 1) :\n"
    ],
    "M2_dotProduct_bound_drops_box": [
        "    (h_box : forall i, Int.natAbs (Y i) <= w i) :\n    dotProduct Y r <= weightedL1 w r :=\n",
        "    :\n    dotProduct Y r <= weightedL1 w r :=\n"
    ],
    "M3_weak_duality_drops_cocycle": [
        "    (h_cocycle : forall gamma, dotProduct Y (sys.applyM gamma) = 0)\n    (gamma : Fin k -> Int) :\n    sys.dualObjective Y <= sys.primalObjective gamma := by\n",
        "    (gamma : Fin k -> Int) :\n    sys.dualObjective Y <= sys.primalObjective gamma := by\n"
    ],
    "M4_weak_duality_strengthened": [
        "    sys.dualObjective Y <= sys.primalObjective gamma := by\n  have h1",
        "    sys.dualObjective Y + 1 <= sys.primalObjective gamma := by\n  have h1"
    ],
    "M5_residual_sign_flipped": [
        "dotProduct Y (sys.residual gamma) = sys.dualObjective Y - dotProduct Y (sys.applyM gamma) := by",
        "dotProduct Y (sys.residual gamma) = sys.dualObjective Y + dotProduct Y (sys.applyM gamma) := by"
    ],
    "M6_optimality_drops_zero_gap": [
        "    (h_gap : sys.primalObjective gammaStar = sys.dualObjective witnessY)\n    (gamma : Fin k -> Int) :\n",
        "    (gamma : Fin k -> Int) :\n"
    ],
    "M7_zero_weight_lemma_drops_weight_hypothesis": [
        "    (h_box : Int.natAbs (Y i) <= w i) (h_w : w i = 0) : Y i = 0 := by",
        "    (h_box : Int.natAbs (Y i) <= w i) : Y i = 0 := by"
    ],
    "M8_zero_weight_fixture_weight_changed": [
        "def zeroWeights : Fin 3 -> Nat := fun i => if i.val = 0 then 0 else 1",
        "def zeroWeights : Fin 3 -> Nat := fun i => if i.val = 0 then 1 else 1"
    ],
    "M9_cocycle_fixture_witness_made_cocycle": [
        "def cocycleFixtureY : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 0",
        "def cocycleFixtureY : Fin 3 -> Int := fun i => if i.val = 0 then 1 else 1"
    ],
    "M10_cocycle_fixture_gauge_zeroed": [
        "def cocycleFixtureGamma : Fin 3 -> Int := fun i => if i.val = 1 then 1 else 0",
        "def cocycleFixtureGamma : Fin 3 -> Int := fun i => if i.val = 1 then 0 else 0"
    ],
    "M11_finSum_add_extra_term": [
        "    finSum n (fun i => f i + g i) = finSum n f + finSum n g := by",
        "    finSum n (fun i => f i + g i) = finSum n f + finSum n g + 1 := by"
    ],
    "M12_finSum_mono_reversed": [
        "    finSum n f <= finSum n g := by\n  induction n with\n  | zero => exact Int.le_refl 0",
        "    finSum n g <= finSum n f := by\n  induction n with\n  | zero => exact Int.le_refl 0"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class GeneralCertificateMutationTests(unittest.TestCase):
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
            path = tmp / "GeneralCertificateMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
