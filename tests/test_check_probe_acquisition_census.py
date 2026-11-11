"""Tests for scripts/check_probe_acquisition_census.py. FINITE_COMPUTATION, n <= 6."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_probe_acquisition_census.py"
spec = importlib.util.spec_from_file_location("check_probe_acquisition_census", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class ProbeAcquisitionTests(unittest.TestCase):
    def test_control_n3(self) -> None:
        ps = m.partitions(3)
        allp = list(range(len(ps)))
        self.assertEqual(len(ps), 5)
        self.assertTrue(all(m.acquires(3, allp, m.complete_table(3, p)) for p in ps))
        self.assertEqual(m.value_masks(3, allp)[0], 3)
        self.assertEqual(m.value_transcripts(3, allp)[0], 3)

    def test_negative_cases_all_refused(self) -> None:
        for name, ok in m.negative_cases():
            self.assertTrue(ok, name)

    def test_short_table_leaves_two(self) -> None:
        missing, tr, cons = m.short_table_case(3)
        self.assertEqual(missing, (1, 2))
        self.assertEqual(len(cons), 2)

    def test_counts_equal_expected(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])
        self.assertEqual(RESULT["unpromised"], m.EXPECTED["unpromised"])
        self.assertEqual(RESULT["exactly"], m.EXPECTED["exactly"])
        self.assertEqual(RESULT["at_most"], m.EXPECTED["at_most"])
        self.assertEqual(RESULT["path2_disagreements"], [])

    def test_half_square(self) -> None:
        for n in range(1, 7):
            self.assertEqual(RESULT["unpromised"][str(n)], n * (n - 1) // 2)

    def test_diagonal_zero_vs_promised(self) -> None:
        for N in range(2, 7):
            self.assertEqual(RESULT["exactly"]["%d,%d" % (N, N)], 0)
            self.assertGreater(m.promised_count(N, N), 0)

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())
        self.assertIn("FINITE_COMPUTATION", buf.getvalue())

    def test_mutation(self) -> None:
        for tab, key in (("unpromised", "4"), ("exactly", "5,3"), ("at_most", "6,4")):
            mut = copy.deepcopy(m.EXPECTED)
            mut[tab][key] += 1
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertTrue(any(x["count"] == "%s[%s]" % (tab, key) for x in r["mismatches"]))
        for key in ("cost", "cost_path2", "at_most_cells_equal_promised"):
            mut = copy.deepcopy(m.EXPECTED)
            mut[key] += 1
            r = m.run_checks(expected=mut)
            self.assertFalse(r["ok"])
            self.assertTrue(any(x["count"] == key for x in r["mismatches"]))


if __name__ == "__main__":
    unittest.main()
