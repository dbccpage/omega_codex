"""Tests for scripts/check_f2_degree_tower.py (F2 degree-tower repair cost, the witness
trichotomy on gauge boards, and the per-operation checker). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_f2_degree_tower.py"

spec = importlib.util.spec_from_file_location("f2_degree_tower", SCRIPT)
dt = importlib.util.module_from_spec(spec)
sys.modules["f2_degree_tower"] = dt
spec.loader.exec_module(dt)

RESULTS = {r["case"]: r for r in dt.run_cases()}


class F2DegreeTowerTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    # -- direct assertions on the values the source states
    def test_simplex_dimensions_and_packets(self):
        for k, dims in ((1, (3, 3)), (2, (6, 4)), (3, (10, 5)), (4, (15, 6)), (62, (2016, 64))):
            seg, pk = dt.unit_packet(k)
            self.assertEqual((seg.previous.domain_dim, seg.residual_dim), dims)
            self.assertEqual((pk["before"]["phi"], pk["before"]["gamma"]), (1, 1))
            self.assertEqual(pk["after"]["class"], dt.EXACT)
            self.assertEqual(pk["repair_cost"], pk["before"]["phi"])

    def test_phi_is_a_true_minimum(self):
        # k = 2: phi of every residual equals the least weight of a repair into the image.
        seg = dt.simplex_boundary_segment(2)
        image = {seg.previous.apply_mask(x) for x in range(1 << seg.previous.domain_dim)}
        for r in range(1 << seg.residual_dim):
            best = min(dt.weight(r ^ v) for v in image)
            self.assertEqual(seg.diagnose(r)["phi"], best)

    def test_weight_two_above_bound_is_refused_not_guessed(self):
        # domain 21 > 20 and a weight-2 residual outside the image: no answer is given.
        m = dt.BinaryMap(21, [[0] * 21, [0] * 21, [0] * 21])
        with self.assertRaises(dt.Coded) as cm:
            dt.phi(m, 0b011)
        self.assertEqual(cm.exception.code, "ExhaustiveSearchTooLarge")
        self.assertEqual(dt.phi(m, 0b001), 1)
        self.assertEqual(dt.phi(m, 0), 0)

    def test_classifier_never_misses_a_separator(self):
        # Every cochain on the loop and the torus gets a verdict that replays.
        for d0, d1, n in ((dt.TRI_D0, dt.LOOP_D1, 3), (dt.TORUS_D0, dt.TORUS_D1, 8)):
            for m in range(1 << n):
                a = dt.from_mask(m, n)
                v = dt.classify(d0, d1, a)
                dt.verify_verdict(d0, d1, a, v)

    def test_torus_counts(self):
        counts = {}
        for m in range(1 << 8):
            v = dt.classify(dt.TORUS_D0, dt.TORUS_D1, dt.from_mask(m, 8))["verdict"]
            counts[v] = counts.get(v, 0) + 1
        # 2^8 cochains: |ker d1| = 2^5 (rank d1 = 3), |im d0| = 2^3 (rank d0 = 3).
        self.assertEqual(counts, {"GAUGE_EXACT": 8, "GLOBAL_H1_OBSTRUCTION": 24,
                                  "LOCAL_CURVATURE": 224})

    def test_refusal_codes_are_exact(self):
        for name, r in RESULTS.items():
            if r["expect"] == "refuse":
                self.assertTrue(r["ok"], name + ": " + r["detail"])

    # -- script as a whole
    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("50/50 cases ok (12 valid accepted, 38 adversarial refused)", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True,
                           text=True, encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 50)

    def test_source_text_has_no_floats(self):
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", src)


def _add(name):
    def t(self):
        self.case_ok(name)
    setattr(F2DegreeTowerTests, "test_" + name.replace(":", "_"), t)


for _name in RESULTS:
    _add(_name)

if __name__ == "__main__":
    unittest.main()
