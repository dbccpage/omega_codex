"""Tests for scripts/check_stabilizer_codes.py (stabilizer code distances with verified
certificates, weight enumerators and MacWilliams, stabilizer entropy vectors, tetron
cochain complexes and their distances, the retracted tetron carrier). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import re
import subprocess
import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_stabilizer_codes.py"
LEAN = ROOT / "lean4/WitnessedDifference/StabilizerCodeDecoding.lean"

spec = importlib.util.spec_from_file_location("check_stabilizer_codes", SCRIPT)
sc = importlib.util.module_from_spec(spec)
sys.modules["check_stabilizer_codes"] = sc
spec.loader.exec_module(sc)

RESULTS = {r["case"]: r for r in sc.run_cases()}


class StabilizerCodesTests(unittest.TestCase):
    def test_every_case_ok(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_case_counts(self):
        valid = [r for r in RESULTS.values() if r["expect"] == "accept"]
        refused = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertGreaterEqual(len(valid), 12)
        self.assertGreaterEqual(len(refused), 25)

    def test_code_parameters(self):
        for name, (words, n, k, d) in sc.CODES.items():
            c = sc.StabilizerCode(words)
            cert = sc.distance(c)
            self.assertEqual((c.n, c.k, cert["distance"]), (n, k, d), name)
            self.assertTrue(sc.verify_distance(words, cert))
        self.assertEqual(sc.StabilizerCode(["XXXX", "ZZZZ", "YYYY"]).rank, 2)

    def test_verifier_does_not_call_the_builder(self):
        cert = sc.distance(sc.StabilizerCode(sc.FIVE))
        saved = (sc.distance, sc.StabilizerCode, sc.strings_of_weight)

        def forbidden(*_a, **_k):
            raise AssertionError("builder called by the verifier")
        try:
            sc.distance = sc.StabilizerCode = sc.strings_of_weight = forbidden
            self.assertTrue(sc.verify_distance(sc.FIVE, cert))
        finally:
            sc.distance, sc.StabilizerCode, sc.strings_of_weight = saved
        cx = sc.tetron(3, 4, "torus")
        cert = sc.class_certificate(cx, sc.column_generator(cx) ^ sc.row_generator(cx))
        saved = sc.coset_minimum
        try:
            sc.coset_minimum = forbidden
            self.assertEqual(sc.verify_class_certificate(cx, cert), 7)
        finally:
            sc.coset_minimum = saved

    def test_forged_certificates_refused(self):
        cert = dict(sc.distance(sc.StabilizerCode(sc.STEANE)))
        cert["distance"] = 4
        with self.assertRaises(sc.Coded):
            sc.verify_distance(sc.STEANE, cert)
        cx = sc.tetron(4, 4, "torus")
        good = sc.class_certificate(cx, sc.row_generator(cx))
        self.assertEqual(sc.verify_class_certificate(cx, good), 4)
        for forged in (dict(good, alpha=good["alpha"] ^ 1),
                       dict(good, cycles=good["cycles"][1:]),
                       dict(good, representative=good["representative"] ^ 1)):
            with self.assertRaises(sc.Coded):
                sc.verify_class_certificate(cx, forged)

    def test_five_qubit_enumerators(self):
        a, b = sc.weight_enumerators(sc.StabilizerCode(sc.FIVE))
        self.assertEqual(a, [1, 0, 0, 0, 15, 0])
        self.assertEqual(b, [1, 0, 0, 30, 15, 18])
        self.assertEqual(sc.macwilliams_recurrence(5, 4, a), b)

    def test_ghz4_monogamy_only(self):
        h = sc.entropy_vector(sc.StabilizerCode(sc.GHZ4), [[q] for q in range(4)])
        self.assertEqual(sc.tripartite(h, 1, 2, 4), 1)
        laws = {law for law, _c, _v in sc.violations(4, h, True)}
        self.assertEqual(laws, {"Monogamy"})

    def test_tetron_tables(self):
        cx = sc.tetron(3, 3, "torus")
        self.assertEqual((cx.nv, cx.ne, cx.nf, cx.rank_d0, cx.rank_d1, cx.dim_h1),
                         (9, 18, 9, 8, 8, 2))
        self.assertEqual(sc.code_distance(sc.tetron(3, 4, "cylinder"))[0], 4)

    def test_lean_tables_match(self):
        """The Lean fixture tables cylD0 and cylD1 are the ones replayed here."""
        text = LEAN.read_text(encoding="utf-8")

        def table(name):
            body = text.split(f"def {name} : List (List Bool) :=", 1)[1].split("\n\n", 1)[0]
            rows = re.findall(r"\[([a-z, ]+)\]", body)
            return [[1 if t.strip() == "true" else 0 for t in r.split(",")] for r in rows]
        self.assertEqual(table("cylD0"), sc.LEAN_CYL_D0)
        self.assertEqual(table("cylD1"), sc.LEAN_CYL_D1)
        for w in sc.FIVE:
            letters = ", ".join("." + c for c in w)
            self.assertIn(f"word [{letters}]", text)

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")

    def test_optimised_python_still_refuses(self):
        out = subprocess.run([sys.executable, "-O", "-B", str(SCRIPT)], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        self.assertIn("FINITE_COMPUTATION: PASS", out.stdout)


if __name__ == "__main__":
    unittest.main()
