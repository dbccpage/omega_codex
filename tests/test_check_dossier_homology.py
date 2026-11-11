"""Tests for scripts/check_dossier_homology.py. FINITE_COMPUTATION, PFP@8050c66."""
from __future__ import annotations

import copy
import importlib.util
import io
import unittest
from contextlib import redirect_stdout
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_dossier_homology.py"
spec = importlib.util.spec_from_file_location("check_dossier_homology", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RESULT = m.run_checks()


class DossierHomologyTests(unittest.TestCase):
    def test_pass(self) -> None:
        self.assertTrue(RESULT["ok"], RESULT["mismatches"])

    def test_four_betti_mismatches(self) -> None:
        total = sum(len(r["declared_mismatches"]) for r in RESULT["results"]["dossiers"])
        self.assertEqual(total, 4)

    def test_torsion_carrier_chain_h2(self) -> None:
        r = m.analyse(m.DOSSIERS[5])
        self.assertEqual(r["dimensions"], [4, 6, 4, 1])
        self.assertEqual(r["free_ranks"], [1, 0, 0, 0])
        self.assertEqual(r["chain_torsion"], {"H2": [2]})
        self.assertEqual(r["mod2"], [1, 0, 1, 1])
        self.assertTrue(r["uct_agrees"])

    def test_smith_certificate_replays(self) -> None:
        for case in m.DOSSIERS:
            for mat in case[3]:
                a = m.transpose(mat)
                u, d, v = m.smith(a)
                inv = m.check_certificate(a, u, d, v)
                self.assertEqual(len(inv), m.rank_q(mat))

    def test_refusals(self) -> None:
        for row in RESULT["results"]["refusals"]:
            self.assertEqual(row["raised"], row["expected"], row["name"])

    def test_changed_data_refused_by_run(self) -> None:
        changed = copy.deepcopy(list(m.DOSSIERS))
        changed[0][3][0][0][0] = 1
        r = m.run_checks(dossiers=tuple(changed))
        self.assertFalse(r["ok"])
        self.assertEqual(r["mismatches"][0]["got"], "R_DATA_DIGEST")

    def test_mutated_expectation_fails(self) -> None:
        mut = copy.deepcopy(m.EXPECTED)
        mut["chain_torsion"][5] = {}
        r = m.run_checks(expected=mut)
        self.assertFalse(r["ok"])
        self.assertTrue(any(x["count"] == "chain_torsion" for x in r["mismatches"]))

    def test_main(self) -> None:
        buf = io.StringIO()
        with redirect_stdout(buf):
            code = m.main([])
        self.assertEqual(code, 0)
        self.assertIn("PASS", buf.getvalue())


if __name__ == "__main__":
    unittest.main()
