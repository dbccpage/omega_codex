"""Tests for scripts/check_complexity_small_instances.py (exact small-instance checks)."""
import importlib.util
import random
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_complexity_small_instances.py"


def load():
    spec = importlib.util.spec_from_file_location("check_complexity_small_instances", SCRIPT)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


class ComplexitySmallInstanceTests(unittest.TestCase):
    def test_script_passes(self):
        result = subprocess.run([sys.executable, "-I", str(SCRIPT)], cwd=ROOT,
                                capture_output=True, text=True, encoding="utf-8")
        self.assertEqual(result.returncode, 0, result.stdout + result.stderr)
        lines = [l for l in result.stdout.splitlines() if l.strip()]
        self.assertEqual(len(lines), 9, result.stdout)
        self.assertTrue(all(l.startswith("PASS ") for l in lines), result.stdout)

    def test_fixtures(self):
        m = load()
        tri = [(0, 1), (1, 2), (0, 2)]
        k4 = [(u, v) for u in range(4) for v in range(u + 1, 4)]
        self.assertEqual(m.max_cut(3, tri), 2)
        self.assertEqual(m.frustration_index(3, tri, [1, 1, 1]), 1)
        self.assertEqual(m.max_cut(4, k4), 4)
        self.assertEqual(m.frustration_index(4, k4, [1] * 6), 2)
        self.assertTrue(m.tag_exists(4, [(0, 1), (1, 2), (2, 3), (0, 3)], 1))
        self.assertEqual(m.sign_sum(3, [(0, 1, 2)]), 6)

    @staticmethod
    def _phi1_fixtures_hold(m):
        tri = [(0, 1), (1, 2), (0, 2)]
        sq = [(0, 1), (1, 2), (2, 3), (0, 3)]
        # c = (1, 1, 1) on the oriented triangle: dual 1 from y = (1, 1, -1), and no potential
        # makes all three edges exact, so the primal optimum is 1.
        # c = (1, 1, 2) = d0 g with g = (0, 1, 2) is exact: both values are 0.
        # the 4-cycle with net circulation 4: primal 4 = dual 4.
        return (m.integer_phi1_and_dual(3, tri, [1, 1, 1]) == (1, 1)
                and m.integer_phi1_and_dual(3, tri, [1, 1, 2]) == (0, 0)
                and m.integer_phi1_and_dual(4, sq, [1, 1, 1, -1]) == (4, 4))

    def test_phi1_fixtures(self):
        self.assertTrue(self._phi1_fixtures_hold(load()))

    def test_broken_phi1_is_detected(self):
        m = load()
        m.integer_phi1_and_dual = lambda n, e, c, box=3: (0, 0)
        self.assertFalse(self._phi1_fixtures_hold(m))

    def test_sn_check_detects_wrong_parity(self):
        m = load()
        self.assertTrue(m.check_sn_characters())
        src = SCRIPT.read_text(encoding="utf-8")
        self.assertIn("return sum(p[i] > p[j] for i in range(len(p)) for j in range(i + 1, len(p))) % 2", src)

    def test_broken_balance_is_detected(self):
        m = load()
        original = m.frustration_index
        try:
            m.frustration_index = lambda n, e, neg: 0
            self.assertFalse(m.check_balance_by_chords(random.Random(20261027)))
        finally:
            m.frustration_index = original

    def test_broken_frustration_is_detected(self):
        m = load()
        original = m.frustration_index
        try:
            m.frustration_index = lambda n, e, neg: original(n, e, neg) + (1 if e else 0)
            self.assertFalse(m.check_frustration_maxcut(random.Random(20261027)))
        finally:
            m.frustration_index = original

    def test_broken_cnf_is_detected(self):
        m = load()
        original = m.cnf_for_zero_set
        try:
            def drop_unit(n, monos):
                nv, cl = original(n, monos)
                return nv, (cl[:-1] if monos else cl)
            m.cnf_for_zero_set = drop_unit
            self.assertFalse(m.check_sign_sum_reduction(random.Random(20261027)))
        finally:
            m.cnf_for_zero_set = original

    def test_broken_bipartite_test_is_detected(self):
        m = load()
        original = m.bipartite
        try:
            m.bipartite = lambda n, e: True
            self.assertFalse(m.check_tags(random.Random(20261027)))
        finally:
            m.bipartite = original


if __name__ == "__main__":
    unittest.main()
