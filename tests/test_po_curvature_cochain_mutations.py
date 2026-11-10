"""Statement mutations of Curvature.CurvatureCochain that must fail to compile.

Each mutation drops a hypothesis, changes a conclusion, a definition or a fixture literal so
that the statement becomes false. A mutation that still compiles means the theorem did
not carry the content it claims. Gated like the other real-Lean mutation tests.
The module imports two Omega modules, so the library build must exist under .lake/build.
"""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest

ROOT = Path(__file__).resolve().parents[1]
SOURCE = ROOT / "lean4/ProjectionObstruction/Curvature/CurvatureCochain.lean"

MUTATIONS = {
    "M1_triple_drops_additivity": [
        "(rBA rCB rCA : Int -> Int) (hadd : RespectsSub rBA)\n    (sc sb sa : Int) :",
        "(rBA rCB rCA : Int -> Int)\n    (sc sb sa : Int) :"
    ],
    "M2_main_drops_tBA_additivity": [
        "(hr : RespectsSub T.rBA) (ht : RespectsSub t.tBA) (sd : Int) :\n    T.delta2_delta1 t sd = T.commutatorKT t sd := by\n  have h1",
        "(hr : RespectsSub T.rBA) (sd : Int) :\n    T.delta2_delta1 t sd = T.commutatorKT t sd := by\n  have h1"
    ],
    "M3_flat_conclusion_one": [
        "    T.delta2_delta1 t sd = 0 := by\n  have h := delta2_delta1_eq",
        "    T.delta2_delta1 t sd = 1 := by\n  have h := delta2_delta1_eq"
    ],
    "M4_legacy_value_changed": [
        "legacyT.delta2_delta1 legacyt 1 = 6 /\\ legacyT.commutatorKT legacyt 1 = 6",
        "legacyT.delta2_delta1 legacyt 1 = 7 /\\ legacyT.commutatorKT legacyt 1 = 6"
    ],
    "M5_legacy_scalar_changed": [
        "  rBA := fun x => 2 * x\n",
        "  rBA := fun x => 3 * x\n"
    ],
    "M6_general_fixture_zero": [
        "(legacyT.curvatureCBA 0) = 6",
        "(legacyT.curvatureCBA 0) = 0"
    ],
    "M7_general_sign_flipped": [
        "= T.curvatureCBA (T.rDC sd) - T.curvatureCBA sc := by",
        "= T.curvatureCBA (T.rDC sd) + T.curvatureCBA sc := by"
    ],
    "M8_tripleD1_sign_changed": [
        "def tripleD1 (rBA : Int -> Int) (hCB hCA hBA : Int) : Int := rBA hCB - hCA + hBA",
        "def tripleD1 (rBA : Int -> Int) (hCB hCA hBA : Int) : Int := rBA hCB - hCA - hBA"
    ],
    "M9_rBA_countermodel_made_additive": [
        "  rBA := fun x => x * x\n",
        "  rBA := fun x => x\n"
    ],
    "M10_tBA_countermodel_made_additive": [
        "  tBA := fun x => x + 1\n",
        "  tBA := fun x => x\n"
    ],
    "M11_flat_drops_dcb_flatness": [
        "(hK : T.curvatureCBA (t.tDC sd) = 0) (hD : T.curvatureDCB sd = 0) :",
        "(hK : T.curvatureCBA (t.tDC sd) = 0) :"
    ],
    "M12_triple_countermodel_value": [
        "      = 2\n    /\\ curvature",
        "      = 1\n    /\\ curvature"
    ],
    "M13_quad_zero_drops_additivity": [
        "(T : QuadRestrictionOpCore Int) (hadd : RespectsSub T.rBA)\n    (sd : Int) :",
        "(T : QuadRestrictionOpCore Int)\n    (sd : Int) :"
    ]
}


@unittest.skipUnless(os.environ.get("OMEGA_TEST_LEAN_MUTATIONS") == "1",
                     "set OMEGA_TEST_LEAN_MUTATIONS=1 to compile real Lean mutations")
class CurvatureCochainMutationTests(unittest.TestCase):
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
            path = tmp / "CurvatureCochainMutant.lean"
            path.write_text(text, encoding="utf-8")
            return subprocess.run(["lean", str(path)], cwd=ROOT, env=self.env,
                                  capture_output=True, text=True, encoding="utf-8")
        finally:
            shutil.rmtree(tmp, ignore_errors=True)


if __name__ == "__main__":
    unittest.main()
