"""Statement mutations of RationalRepairMinima that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports AnnulusRepairMinimum and CertificateCountermodels; LEAN_PATH points at
the library build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/WitnessedDifference/RationalRepairMinima.lean"

MUTATIONS = {
    "M1_annulus_rational_minimum_ten": [
        "theorem annulus_rational_minimum : RationalMinimum 9 := by",
        "theorem annulus_rational_minimum : RationalMinimum 10 := by"
    ],
    "M2_scaled_lower_bound_ten": [
        "(f : Fin 6 → Int) : 9 * k ≤ scaledResidual k f := by",
        "(f : Fin 6 → Int) : 10 * k ≤ scaledResidual k f := by"
    ],
    "M3_half_primal_below_minimum": [
        "theorem half_primal_attains : scaledResidual 2 primal = 9 * 2 := by",
        "theorem half_primal_attains : scaledResidual 2 primal = 8 * 2 := by"
    ],
    "M4_third_indicator_at_minimum": [
        "theorem third_indicator_above : scaledResidual 3 thirdIndicator0 = 29 := by",
        "theorem third_indicator_above : scaledResidual 3 thirdIndicator0 = 27 := by"
    ],
    "M5_integrality_third_gauge_exact": [
        "theorem integrality_half_gauge_exact : (scaleSys intSys 2).primalObjective (fun _ => 1) = 0 := by",
        "theorem integrality_half_gauge_exact : (scaleSys intSys 3).primalObjective (fun _ => 1) = 0 := by"
    ],
    "M6_integrality_rational_optimum_one": [
        "theorem integrality_rational_optimum : RationalOptimum intSys 0 := by",
        "theorem integrality_rational_optimum : RationalOptimum intSys 1 := by"
    ],
    "M7_diamond_rational_optimum_seven": [
        "theorem diamond_rational_optimum : RationalOptimum diamondSystem 8 := by",
        "theorem diamond_rational_optimum : RationalOptimum diamondSystem 7 := by"
    ],
    "M8_overlap_rational_optimum_two": [
        "theorem overlap_rational_optimum : RationalOptimum overlapSystem 1 := by",
        "theorem overlap_rational_optimum : RationalOptimum overlapSystem 2 := by"
    ],
    "M9_annulus_attainment_drops_nonneg_scale": [
        "theorem scaled_at_int (k : Int) (hk : 0 ≤ k) (a : Fin 6 → Int) :",
        "theorem scaled_at_int (k : Int) (a : Fin 6 → Int) :"
    ],
    "M10_sys_attainment_drops_homogeneity": [
        "theorem sys_scaled_at_int {m n : Nat} (S : DiscreteLinearSystem m n) (hS : Homogeneous S)",
        "theorem sys_scaled_at_int {m n : Nat} (S : DiscreteLinearSystem m n)"
    ],
    "M11_triangle_optimum_drops_sum_nonneg": [
        "theorem triangle_rational_optimum (a b c : Int) (hs : 0 ≤ a + b + c) :",
        "theorem triangle_rational_optimum (a b c : Int) :"
    ],
    "M12_weak_duality_drops_cocycle": [
        "(h_cocycle : ∀ g, dotProduct Y (S.applyM g) = 0) (k : Int) (g : Fin n → Int) :",
        "(k : Int) (g : Fin n → Int) :"
    ],
    "M13_qabs_scaling_drops_nonneg": [
        "theorem qabs_mul_nonneg (k x : Int) (hk : 0 ≤ k) :",
        "theorem qabs_mul_nonneg (k x : Int) :"
    ],
    "M14_scaleSys_forgets_scale": [
        "  curvatureK := fun i => k * S.curvatureK i\n",
        "  curvatureK := fun i => S.curvatureK i\n"
    ],
    "M15_integrality_certificate_scale_three": [
        "def scaledIntegralityCertificate : DualWitnessCertificateCore (scaleSys intSys 2) :=\n  DualWitnessCertificateCore.ofBoxCocycle (scaleSys intSys 2)",
        "def scaledIntegralityCertificate : DualWitnessCertificateCore (scaleSys intSys 3) :=\n  DualWitnessCertificateCore.ofBoxCocycle (scaleSys intSys 3)"
    ],
    "M16_rescale_drops_nonneg_factor": [
        "theorem scaled_rescale (c k : Int) (hc : 0 ≤ c) (f : Fin 6 → Int) :",
        "theorem scaled_rescale (c k : Int) (f : Fin 6 → Int) :"
    ],
    "X1_sys_rescale_drop_hc": [
        "    (c k : Int) (hc : 0 ≤ c) (g : Fin n → Int) :\n    (scaleSys S (c * k))",
        "    (c k : Int) (g : Fin n → Int) :\n    (scaleSys S (c * k))"
    ],
    "X2_certificate_drop_gap": [
        "    (h_gap : S.primalObjective gammaStar = S.dualObjective Y) :\n    RationalOptimum",
        "    :\n    RationalOptimum"
    ],
    "X3_gap_not_zero": [
        "RationalOptimum intSys 0 ∧ ¬ RationalOptimum intSys 1 ∧",
        "RationalOptimum intSys 0 ∧ ¬ RationalOptimum intSys 0 ∧"
    ],
    "X4_triangle_lb_plus_one": [
        "    k * (a + b + c) ≤ (scaleSys (triSys a b c) k).primalObjective g := by",
        "    k * (a + b + c + 1) ≤ (scaleSys (triSys a b c) k).primalObjective g := by"
    ],
    "X5_scaled_cert_scale_one": [
        "    Nonempty (DualWitnessCertificateCore (scaleSys intSys 2)) ∧",
        "    Nonempty (DualWitnessCertificateCore (scaleSys intSys 1)) ∧"
    ],
    "X6_scaledResidual_unscaled": [
        "  sumOver allEdges (fun e => unitW e * qabs (k * delta e - d0 f e))",
        "  sumOver allEdges (fun e => unitW e * qabs (delta e - d0 f e))"
    ],
    "X7_triangle_needs_sum_nonneg_positive_claims": [
        "¬ RationalOptimum (triSys (-5) 0 0) (-5 + 0 + 0)",
        "¬ RationalOptimum (triSys 5 0 0) (5 + 0 + 0)"
    ],
    "X8_cost_well_defined_drops_cross_multiplication": [
        "(f f' : Fin 6 → Int)\n    (h : ∀ v, k' * f v = k * f' v) :",
        "(f f' : Fin 6 → Int) :"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class RationalRepairMinimaMutationTests(unittest.TestCase):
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
            path = tmp / "RationalRepairMinimaMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
