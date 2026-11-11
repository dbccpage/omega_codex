"""Statement mutations of MinkowskiRepair that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports CycleL1Minimum; LEAN_PATH points at the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/MinkowskiRepair.lean"

MUTATIONS = {
    "M1_diag_l1_interval_swapped": [
        "      -max a b ≤ alpha ∧ alpha ≤ -min a b := by",
        "      -min a b ≤ alpha ∧ alpha ≤ -max a b := by"
    ],
    "M2_diag_l2_bound_unscaled": [
        "(a - b) * (a - b) ≤ 2 * l2sq (resid (a, b) (diagLine alpha)) := by",
        "(a - b) * (a - b) ≤ l2sq (resid (a, b) (diagLine alpha)) := by"
    ],
    "M3_diag_linf_minimiser_wrong": [
        "= (a - b).natAbs ↔ 2 * alpha = -(a + b) := by\n  unfold linf",
        "= (a - b).natAbs ↔ alpha = -(a + b) := by\n  unfold linf"
    ],
    "M4_skew_l1_minimiser_wrong": [
        "↔ 2 * alpha = -b := by",
        "↔ 2 * alpha = -a := by"
    ],
    "M5_skew_l2_minimiser_wrong": [
        "5 * alpha = -(a + 2 * b) := by",
        "5 * alpha = -(2 * a + b) := by"
    ],
    "M6_skew_linf_bound_factor_two": [
        "(2 * a - b).natAbs ≤ 3 * linf (resid (a, b) (skewLine alpha)) := by",
        "(2 * a - b).natAbs ≤ 2 * linf (resid (a, b) (skewLine alpha)) := by"
    ],
    "M7_repair_mass_three": [
        "theorem repair_mass_ge_two (alpha : Int) : 2 ≤",
        "theorem repair_mass_ge_two (alpha : Int) : 3 ≤"
    ],
    "M8_repair_mass_attained_three": [
        "l1 (resid (1, -1) (diagLine 0)) = 2 := by decide",
        "l1 (resid (1, -1) (diagLine 0)) = 3 := by decide"
    ],
    "M9_exact_cochain_called_inexact": [
        "diagLine alpha ≠ (1, -1)",
        "diagLine alpha ≠ (1, 1)"
    ],
    "M10_zero_l1_strict_product": [
        "↔ a * b ≤ 0 := by",
        "↔ a * b < 0 := by"
    ],
    "M11_skew_common_minimiser_wrong_line": [
        "(2 * a - b).natAbs) ↔ b = 2 * a := by",
        "(2 * a - b).natAbs) ↔ b = -2 * a := by"
    ],
    "M12_skew_pair_l2_value": [
        "= 225 ∧",
        "= 224 ∧"
    ],
    "M13_r2_linf_set_is_l1_set": [
        "linf (resid (d, -d) (diagLine alpha)) = d.natAbs ↔ alpha = 0 := by",
        "linf (resid (d, -d) (diagLine alpha)) = d.natAbs ↔ alpha.natAbs ≤ d.natAbs := by"
    ],
    "M14_mid_attains_drops_hypothesis": [
        "theorem diag_mid_attains_all (a b alpha : Int) (h : 2 * alpha = -(a + b)) :",
        "theorem diag_mid_attains_all (a b alpha : Int) :"
    ],
    "M15_needs_half_wrong_value": [
        "2 * linf (resid (1, 0) (diagLine alpha)) ≠ 1 := by",
        "2 * linf (resid (1, 0) (diagLine alpha)) ≠ 2 := by"
    ],
    "M16_r2_l2_minimiser_one": [
        "= 2 * (d * d) ↔ alpha = 0 := by",
        "= 2 * (d * d) ↔ alpha = 1 := by"
    ],
    "M17_l1_wider_flipped": [
        "l2sq (resid (1, -1) (diagLine 1)) ≠ 2 := by",
        "l2sq (resid (1, -1) (diagLine 1)) = 2 := by"
    ],
    "M18_repair_set_strict": [
        "↔ alpha.natAbs ≤ d.natAbs := by\n  unfold l1",
        "↔ alpha.natAbs < d.natAbs := by\n  unfold l1"
    ],
    "M19_skew_line_slope_one": [
        "def skewLine (alpha : Int) : Int × Int := (-alpha, -(2 * alpha))",
        "def skewLine (alpha : Int) : Int × Int := (-alpha, -(1 * alpha))"
    ],
    "M20_diag_zero_l2_wrong": [
        "(a - b) * (a - b) ↔ a + b = 0 := by",
        "(a - b) * (a - b) ↔ a - b = 0 := by"
    ],
    "M21_diag_zero_linf_wrong": [
        "2 * linf (resid (a, b) (diagLine 0)) = (a - b).natAbs ↔ a + b = 0",
        "2 * linf (resid (a, b) (diagLine 0)) = (a - b).natAbs ↔ a = 0"
    ],
    "M22_skew_zero_l1_wrong": [
        "= (2 * a - b).natAbs ↔ b = 0 := by",
        "= (2 * a - b).natAbs ↔ a = 0 := by"
    ],
    "M23_skew_zero_l2_wrong": [
        "↔ a + 2 * b = 0 := by",
        "↔ 2 * a + b = 0 := by"
    ],
    "M24_skew_zero_linf_wrong": [
        "3 * linf (resid (a, b) (skewLine 0)) = (2 * a - b).natAbs ↔ a + b = 0",
        "3 * linf (resid (a, b) (skewLine 0)) = (2 * a - b).natAbs ↔ a = b"
    ],
    "M25_skew_linf_iff_wrong": [
        "↔ 3 * alpha = -(a + b) := by",
        "↔ 3 * alpha = -(a + 2 * b) := by"
    ],
    "M26_diag_attained_sign": [
        "l1 (resid (a, b) (diagLine (-a))) = (a - b).natAbs ∧",
        "l1 (resid (a, b) (diagLine a)) = (a - b).natAbs ∧"
    ],
    "M27_mass_scaled_three": [
        "2 * d.natAbs ≤ l1 (resid (d, -d) (diagLine alpha))",
        "3 * d.natAbs ≤ l1 (resid (d, -d) (diagLine alpha))"
    ],
    "M28_skew_weighted_weights_swapped": [
        "      2 * (resid (a, b) (skewLine alpha)).1.natAbs + (resid (a, b) (skewLine alpha)).2.natAbs := by",
        "      (resid (a, b) (skewLine alpha)).1.natAbs + 2 * (resid (a, b) (skewLine alpha)).2.natAbs := by"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class MinkowskiRepairMutationTests(unittest.TestCase):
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
            path = tmp / "MinkowskiRepairMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
