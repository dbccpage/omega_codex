"""Statement mutations of CertificateCountermodels that must fail to compile.

Each mutation changes a definition, a theorem statement, a hypothesis or a fixture so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports DualWitness.GeneralCertificate, so LEAN_PATH points at the built
library (the library must be built before this test is run).
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/DualWitness/CertificateCountermodels.lean"

MUTATIONS = {
    "M1_filled_better_gauge_value": [
        "filledSystem.primalObjective (vec3 (-3) (-2) 0) = 0 ∧",
        "filledSystem.primalObjective (vec3 (-3) (-2) 0) = 1 ∧"
    ],
    "M2_filled_claims_change": [
        "curvatureK := vec3 1 2 3\n",
        "curvatureK := vec3 1 2 4\n"
    ],
    "M3_zero_gap_unbalanced_is_cocycle": [
        "    ¬ (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0) (triangleSystem.applyM g) = 0) := by",
        "    (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0) (triangleSystem.applyM g) = 0) := by"
    ],
    "M4_integrality_claim_even": [
        "  curvatureK := fun _ => 1\n  weights := fun _ => 1\n\n/-- The same system",
        "  curvatureK := fun _ => 2\n  weights := fun _ => 1\n\n/-- The same system"
    ],
    "M5_integrality_bound_two": [
        "theorem integrality_primal_ge_one (g : Fin 1 -> Int) : 1 ≤",
        "theorem integrality_primal_ge_one (g : Fin 1 -> Int) : 2 ≤"
    ],
    "M6_doubled_defect_not_exact": [
        "intSys2.primalObjective (fun _ => 1) = 0",
        "intSys2.primalObjective (fun _ => 1) = 1"
    ],
    "M7_lower_bound_too_large": [
        "    a + b + c ≤ (triSys a b c).primalObjective g := by",
        "    a + b + c + 1 ≤ (triSys a b c).primalObjective g := by"
    ],
    "M7b_value_at_zero_drops_nonneg": [
        "theorem triSys_value_at_zero (a b c : Int) (ha : 0 ≤ a) (hb",
        "theorem triSys_value_at_zero (a b c : Int) (hb"
    ],
    "M8_value_at_zero_off_by_one": [
        "    (triSys a b c).primalObjective triangleGammaStar = a + b + c := by\n  have h2",
        "    (triSys a b c).primalObjective triangleGammaStar = a + b + c + 1 := by\n  have h2"
    ],
    "M9_coboundary_literal": [
        "vec3 1 1 (-2) i = triangleCoboundary (vec3 0 1 2) i",
        "vec3 1 1 (-1) i = triangleCoboundary (vec3 0 1 2) i"
    ],
    "M10_diamond_potential": [
        "def diamondGammaStar : Fin 4 -> Int := vec4 0 (-3) (-3) (-2)",
        "def diamondGammaStar : Fin 4 -> Int := vec4 0 (-3) (-3) (-1)"
    ],
    "M11_diamond_dual_not_circulation": [
        "def diamondY : Fin 5 -> Int := vec5 1 2 2 (-1) (-1)",
        "def diamondY : Fin 5 -> Int := vec5 1 2 2 (-1) 0"
    ],
    "M12_chord_value": [
        "diamondSystem.primalObjective diamondChordGauge = 26 ∧",
        "diamondSystem.primalObjective diamondChordGauge = 25 ∧"
    ],
    "M13_diamond_weights_unit": [
        "weights := fun i => Int.natAbs (diamondClaims i)",
        "weights := fun _ => 1"
    ],
    "M14_overlap_sum_literal": [
        "      Int.natAbs (overlapSystem.dualObjective overlapC2) = 2 := by",
        "      Int.natAbs (overlapSystem.dualObjective overlapC2) = 3 := by"
    ],
    "M15_overlap_claim_changes": [
        "curvatureK := vec5 0 0 1 0 0",
        "curvatureK := vec5 0 0 2 0 0"
    ],
    "M16_211_residual_annihilates": [
        "((triSys 2 1 1).applyM (vec3 1 0 0)) ≠ 0",
        "((triSys 2 1 1).applyM (vec3 1 0 0)) = 0"
    ],
    "M18_only_gap_witness_nonzero": [
        "(∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i) ∧\n    (∀ g : Fin 3 -> Int, dotProduct (vec3 0 0 0)",
        "(∀ i : Fin 3, Int.natAbs (vec3 0 0 0 i) ≤ triangleSystem.weights i) ∧\n    (∀ g : Fin 3 -> Int, dotProduct (vec3 1 0 0)"
    ],
    "M19_300_edge2_nonzero_residual": [
        "(triSys 3 0 0).curvatureK ⟨2, by decide⟩ = 0)",
        "(triSys 3 0 0).curvatureK ⟨2, by decide⟩ = 1)"
    ],
    "M20_300_value": [
        "(triSys 3 0 0).primalObjective triangleGammaStar = 3 ∧",
        "(triSys 3 0 0).primalObjective triangleGammaStar = 4 ∧"
    ],
    "M21_overlap_optimum_two": [
        "(∀ g : Fin 4 -> Int, 1 ≤ overlapSystem.primalObjective g) ∧",
        "(∀ g : Fin 4 -> Int, 2 ≤ overlapSystem.primalObjective g) ∧"
    ],
    "M22_normalised_bound_strict": [
        "(Int.natAbs (overlapSystem.dualObjective overlapC2) : Int) ≤ overlapSystem.primalObjective g := by",
        "(Int.natAbs (overlapSystem.dualObjective overlapC2) : Int) < overlapSystem.primalObjective g := by"
    ],
    "M23_111_optimum_four": [
        "(∀ g : Fin 3 -> Int, 3 ≤ (triSys 1 1 1).primalObjective g) ∧",
        "(∀ g : Fin 3 -> Int, 4 ≤ (triSys 1 1 1).primalObjective g) ∧"
    ],
    "M24_exact_claims_nonzero": [
        "(triSys 1 1 (-2)).primalObjective (vec3 0 1 2) = 0",
        "(triSys 1 1 (-2)).primalObjective (vec3 0 1 2) = 1"
    ],
    "M25_repair_cost": [
        "(triSys 1 1 1).primalObjective (vec3 0 1 2) = 3 := by",
        "(triSys 1 1 1).primalObjective (vec3 0 1 2) = 2 := by"
    ],
    "M26_needs_nonneg_flipped": [
        "(triSys 1 (-1) 0).primalObjective triangleGammaStar ≠ 1 + (-1) + 0",
        "(triSys 1 (-1) 0).primalObjective triangleGammaStar = 1 + (-1) + 0"
    ],
    "M17_box_fixture_unit_weights": [
        "  weights := fun _ => 0\n\n/-- Fixture failing only the box",
        "  weights := fun _ => 1\n\n/-- Fixture failing only the box"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CertificateCountermodelsMutationTests(unittest.TestCase):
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
            path = tmp / "CertificateCountermodelsMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
