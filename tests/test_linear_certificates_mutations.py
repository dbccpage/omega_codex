"""Statement mutations of LinearCertificates that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports WitnessedDifference.EmpiricalRepair; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/DualWitness/LinearCertificates.lean"

MUTATIONS = {
    "M1_fixture_value_eight": [
        "dot 2 fxC fxX = 7 ∧ dot 3 fxY fxB = 7",
        "dot 2 fxC fxX = 8 ∧ dot 3 fxY fxB = 8"
    ],
    "M2_fixture_dual_infeasible": [
        "def fxY : Nat → Int := vec [0, 1, 1]",
        "def fxY : Nat → Int := vec [0, 1, 0]"
    ],
    "M3_fixture_optimum_six": [
        "dot 2 fxC z ≤ 7 := by",
        "dot 2 fxC z ≤ 6 := by"
    ],
    "M4_farkas_scaled_drops_positive_scale": [
        "(hD : 0 < D) (hy : ∀ i, i < m → 0 ≤ y i)",
        "(hy : ∀ i, i < m → 0 ≤ y i)"
    ],
    "M5_weak_duality_drops_x_nonneg": [
        "(hx : ∀ j, j < n → 0 ≤ x j) (hAx : ∀ i, i < m → mulVec n a x i ≤ b i)\n    (hy :",
        "(hAx : ∀ i, i < m → mulVec n a x i ≤ b i)\n    (hy :"
    ],
    "M6_mulVec_transposed": [
        "  sum n (fun j => a i j * x j)\n",
        "  sum n (fun j => a j i * x j)\n"
    ],
    "M7_left_null_fixture_consistent": [
        "vec [1, 3] i :=\n  left_null_refutes 2 2",
        "vec [1, 2] i :=\n  left_null_refutes 2 2"
    ],
    "M8_ray_unbounded_drops_positive_value": [
        "(hcd : 0 < dot n c d) :",
        ":"
    ],
    "M9_left_null_scaled_drops_nonzero_scale": [
        "(hD : D ≠ 0) (hy : ∀ j, j < n → vecMul m a y j = 0)",
        "(hy : ∀ j, j < n → vecMul m a y j = 0)"
    ],
    "M10_dual_optimal_direction": [
        "dot m y b ≤ dot m y' b",
        "dot m y' b ≤ dot m y b"
    ],
    "M11_ray_value_sign": [
        "= dot n c x + t * dot n c d := by",
        "= dot n c x - t * dot n c d := by"
    ],
    "M12_farkas_fixture_feasible": [
        "(vec [1, -3]) x :=",
        "(vec [1, 3]) x :="
    ],
    "M13_primal_feasible_reversed": [
        "(∀ j, j < n → 0 ≤ x j) ∧ ∀ i, i < m → mulVec n a x i ≤ b i\n",
        "(∀ j, j < n → 0 ≤ x j) ∧ ∀ i, i < m → b i ≤ mulVec n a x i\n"
    ],
    "M14_zero_gap_drops_gap": [
        "(gap : dot n c x = dot m y b) :\n    ∀ z, PrimalFeasible",
        ":\n    ∀ z, PrimalFeasible"
    ],
    "M15_ray_feasible_drops_t_nonneg": [
        "(t : Int) (ht : 0 ≤ t) :",
        "(t : Int) :"
    ],
    "M16_scaled_optimum_unscaled": [
        "dot n c z ≤ D * dot n c x := by",
        "dot n c z ≤ dot n c x := by"
    ],
    "M17_weak_duality_scaled_drops_scale": [
        "dot n c x ≤ D * dot m y b := by",
        "dot n c x ≤ dot m y b := by"
    ],
    "M18_farkas_unscaled_drops_dual_nonneg": [
        "(hy : ∀ i, i < m → 0 ≤ y i) (hyA : ∀ j, j < n → 0 ≤ vecMul m a y j)\n    (hb : dot m y b < 0) :\n    ¬ ∃ x, PrimalFeasible",
        "(hy : ∀ i, i < m → 0 ≤ y i)\n    (hb : dot m y b < 0) :\n    ¬ ∃ x, PrimalFeasible"
    ],
    "M19_left_null_unscaled_zero_value": [
        "(hb : dot m y b ≠ 0) :\n    ¬ ∃ x, ∀ i, i < m → mulVec n a x i = b i",
        "(hb : dot m y b = 0) :\n    ¬ ∃ x, ∀ i, i < m → mulVec n a x i = b i"
    ],
    "M20_farkas_free_weak_annihilation": [
        "(hyA : ∀ j, j < n → vecMul m a y j = 0)\n    (hb : dot m y b < 0) :",
        "(hyA : ∀ j, j < n → 0 ≤ vecMul m a y j)\n    (hb : dot m y b < 0) :"
    ],
    "M21_countermodel_farkas_value_negative": [
        "¬ dot 1 (vec [1]) (vec [0]) < 0 ∧\n    PrimalFeasible 1 1 (mat [[1]])",
        "¬ dot 1 (vec [1]) (vec [-1]) < 0 ∧\n    PrimalFeasible 1 1 (mat [[1]])"
    ],
    "M22_countermodel_ray_d_made_nonneg": [
        "¬ PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (fun j => vec [0] j + 1 * vec [-1] j)",
        "¬ PrimalFeasible 1 1 (mat [[0]]) (vec [0]) (fun j => vec [0] j + 1 * vec [1] j)"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class LinearCertificatesMutationTests(unittest.TestCase):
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
            path = tmp / "LinearCertificatesMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
