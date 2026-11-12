"""Tests for scripts/check_ks_frame_censuses.py (Cabello frame polytope census, linear
Gleason nullity, F2 parity, the rho2 gap, Clifton-Kent on Peres 33, Kochen-Specker
certificates for Peres 33 and the 49-ray Q^3 box). FINITE_COMPUTATION."""
from __future__ import annotations

import copy
import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_ks_frame_censuses.py"

spec = importlib.util.spec_from_file_location("check_ks_frame_censuses", SCRIPT)
ks = importlib.util.module_from_spec(spec)
sys.modules["check_ks_frame_censuses"] = ks
spec.loader.exec_module(ks)

CERTS = ks.build_all()
RESULTS = {r["case"]: r for r in ks.run_cases(CERTS)}


class KsFrameCensusTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_146_by_two_fresh_enumerations(self):
        rays = ks.CABELLO_RAYS
        frames = ks.orthogonal_frames(rays, 4)
        a, examined = ks.enumerate_vertices_by_bases(rays, frames, comb(18, 9))
        b = ks.enumerate_vertices_by_graph(rays, frames)
        self.assertEqual(examined, 48620)
        self.assertEqual(len(a), 146)
        self.assertEqual(a, b)
        self.assertTrue(all((2 * x).denominator == 1 for v in a for x in v))

    def test_budget_refusal(self):
        frames = ks.orthogonal_frames(ks.CABELLO_RAYS, 4)
        with self.assertRaises(ks.Refusal):
            ks.enumerate_vertices_by_bases(ks.CABELLO_RAYS, frames, comb(18, 9) - 1)

    def test_spectral_counts(self):
        d = RESULTS["cabello_146_spectra"]["detail"]
        self.assertEqual(d["spectral"], {"at_minus_half": 26, "above_minus_quarter": 120})
        self.assertEqual(sorted(d["charpoly_classes"].values()), [2, 24, 48, 72])

    def test_support_type_decompositions(self):
        d = RESULTS["cabello_146"]["detail"]
        self.assertEqual((d["no_weight_one_ray"], d["some_weight_one_ray"]), (50, 96))
        t = d["support_types"]
        self.assertEqual((t["0e+C3+C3+C3"], t["1e+C7"] + t["2e+C5"], t["3e+C3"] + t["0e+C9"]),
                         (2, 72, 72))

    def test_rho2_values(self):
        d = ks.verify_rho2(ks.RHO2)
        self.assertEqual((d["minor_2x2"], d["value_at_(2,1,0,0)"]), ("-1/16", "-1/2"))
        pure = [[Fraction(int(i == j == 0)) for j in range(4)] for i in range(4)]
        with self.assertRaises(ks.Refusal):  # a state is not a gap witness
            ks.verify_rho2(pure)

    def test_clifton_kent_range(self):
        d = RESULTS["clifton_kent_peres33"]["detail"]
        self.assertEqual((d["excess"], d["min"], d["max"]), (12, "7/30", "13/30"))

    def test_peres_triads_without_pairs_is_not_a_refutation(self):
        cert = copy.deepcopy(CERTS["peres33"])
        rays = ks.quadratic_rays(2, False)
        _pairs, triads = ks.ks_system(rays)
        with self.assertRaises(ks.Refusal):
            ks.verify_refutation(33, [], triads, cert["tree"])

    def test_q3_core_matches_lean(self):
        self.assertEqual(ks._lean_core()[0], ks.Q3_CORE)
        d = RESULTS["q3_49"]["detail"]
        self.assertEqual((d["core_vectors"], d["core_frames"], d["core_leaves"]), (54, 39, 6))

    def test_script_exit_and_summary(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True,
                           text=True, encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 24)
        self.assertEqual(sum(1 for c in rep["cases"] if not c["valid"]), 16)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)
        self.assertNotIn("import math\n", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(KsFrameCensusTests, "test_case_" + name, t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
