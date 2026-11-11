"""Tests for scripts/check_history_depth_selection.py. FINITE_COMPUTATION at the stated bound."""
from __future__ import annotations

import importlib.util
import io
import subprocess
import sys
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_history_depth_selection.py"

spec = importlib.util.spec_from_file_location("check_history_depth_selection", SCRIPT)
chs = importlib.util.module_from_spec(spec)
spec.loader.exec_module(chs)

RESULT = chs.run_checks()


class SelectionTests(unittest.TestCase):
    def test_control_forever_law_survives_and_witness_reverified(self) -> None:
        forever = (0,) * 9
        self.assertTrue(chs.replays(forever))
        self.assertEqual(chs.run_law(forever, 0, 3), (0, 1, 2, 0))
        self.assertTrue(RESULT["witness_reverified"])
        self.assertEqual(RESULT["witness_found"], [[0, 4], [1, 2], [2, 1]])

    def test_negative_law_outside_survivors(self) -> None:
        self.assertFalse(chs.replays((1,) * 9))

    def test_negative_size2_claim_refused(self) -> None:
        self.assertEqual(RESULT["subsets_succeeding_size_2"], 0)
        self.assertEqual(RESULT["subsets_succeeding_size_1"], 0)

    def test_negative_depth_claim_refused(self) -> None:
        t0, _ = chs.realised_tapes(0)
        t1, _ = chs.realised_tapes(1)
        self.assertNotIn((0, 1, 1, 0), t0)
        self.assertIn((0, 1, 1, 0), t1)
        self.assertEqual(RESULT["negative_refusals"], 4)

    def test_every_count_matches_expected(self) -> None:
        self.assertEqual(RESULT["mismatches"], [])
        self.assertTrue(RESULT["ok"])
        for key, value in chs.EXPECTED.items():
            self.assertEqual(RESULT[key], value, key)

    def test_host_readout_is_labelled(self) -> None:
        self.assertIn("HOST READOUT", RESULT["host_readout_note"])
        self.assertIn("host_readout_classes", RESULT)

    def test_main_end_to_end(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = chs.main([])
        out = buf.getvalue()
        self.assertEqual(code, 0)
        self.assertIn("PASS", out)
        self.assertIn("FINITE_COMPUTATION", out)

    def test_script_subprocess(self) -> None:
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0)
        self.assertIn("PASS", p.stdout)

    def test_mutations_are_caught(self) -> None:
        for key in ("residual_classes", "depth2_tapes", "host_readout_classes", "min_burden_record"):
            mutated = dict(chs.EXPECTED)
            mutated[key] += 1
            r = chs.run_checks(expected=mutated)
            self.assertFalse(r["ok"], key)
            self.assertIn(key, [m["count"] for m in r["mismatches"]])


if __name__ == "__main__":
    unittest.main()
