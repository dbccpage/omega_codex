"""Tests for scripts/check_record_reading_lift.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_record_reading_lift.py"
spec = importlib.util.spec_from_file_location("check_record_reading_lift", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

COMPUTED = m.compute()
RESULT = m.run_checks(computed=COMPUTED)


class RecordReadingLiftTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_key_padding(self) -> None:
        self.assertEqual(m.key_at([0], 0, 3), (0, 0, 0))
        self.assertEqual(m.key_at([0, 1], 1, 3), (0, 0, 1))
        self.assertEqual(m.key_at([0, 1, 2, 0, 1], 4, 3), (2, 0, 1))

    def test_answers_write_their_demands(self) -> None:
        self.assertEqual(m.run(m.ANSWER0, 2, m.OPS, 0, 3), m.DEMAND0)
        self.assertEqual(m.run(m.ANSWER1, 3, m.OPS, 0, 5), m.DEMAND1)

    def test_counts(self) -> None:
        r = RESULT["results"]
        self.assertEqual((r["step0"]["rung0_writers"], r["step0"]["rung0_programs"]), (0, 64))
        self.assertEqual((r["step1"]["rung1_writers"], r["step1"]["rung1_programs"]), (0, 262144))
        self.assertEqual((r["step0"]["tied_minima"], r["step0"]["min_cost"]), (2, 3))
        self.assertEqual((r["step1"]["tied_minima"], r["step1"]["min_cost"]), (16, 5))

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])

    def test_transcription_digest(self) -> None:
        self.assertEqual(m.data_digest(m.transcription()), m.DATA_SHA256)
        changed = (m.OPS[0], m.OPS[1], (1, 2, 1))
        with self.assertRaises(m.Refusal) as ctx:
            m.admit_transcription(m.transcription(ops=changed))
        self.assertEqual(ctx.exception.code, "R_DATA_DIGEST")
        swapped = dict(m.ANSWER1)
        swapped[(2, 0, 1)] = 0
        with self.assertRaises(m.Refusal):
            m.admit_transcription(m.transcription(answers=(m.ANSWER0, swapped)))

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["step1"]["tied_minima"] = 15
        r = m.run_checks(expected=mut, computed=COMPUTED)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["count"] == "step1" for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
