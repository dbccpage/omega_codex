"""Tests for scripts/check_drop_one_imports.py (QM-207..211 proxy matrix, import-bundle
witnesses, the noisy-Born pairing rival and the integer census of roots of -I).
FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_drop_one_imports.py"

spec = importlib.util.spec_from_file_location("check_drop_one_imports", SCRIPT)
d1 = importlib.util.module_from_spec(spec)
sys.modules["check_drop_one_imports"] = d1
spec.loader.exec_module(d1)

RESULTS = {r["case"]: r for r in d1.run_cases()}


class DropOneImportsTests(unittest.TestCase):
    def case_ok(self, name):
        self.assertIn(name, RESULTS)
        self.assertTrue(RESULTS[name]["ok"], RESULTS[name]["detail"])

    def test_every_case_ok(self):
        for name in RESULTS:
            with self.subTest(case=name):
                self.case_ok(name)

    def test_case_counts(self):
        accept = [r for r in RESULTS.values() if r["expect"] == "accept"]
        refuse = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertEqual(len(accept), 5)
        self.assertGreaterEqual(len(refuse), 2)

    def test_proxy_matrix_is_computed_from_data(self):
        matrix = d1.admission_matrix(d1.proxy_models())
        names = list(matrix)
        ids = [pid for pid, _fn in d1.PREDICATES]
        for k, name in enumerate(names):
            for j, pid in enumerate(ids):
                self.assertEqual(matrix[name][pid], j != k, (name, pid))
        # a mutated model changes the computed entry, so the entries are not stored flags
        models = d1.proxy_models()
        models["M_-209"]["observables"] = (d1.PAULI_X, d1.PAULI_Z)
        self.assertTrue(d1.admission_matrix(models)["M_-209"]["QM-209"])
        with self.assertRaises(d1.Refusal):
            d1.check_proxy_matrix(models)

    def test_p207_reads_the_matrices(self):
        models = d1.proxy_models()
        self.assertTrue(d1.p207_phase_fiber(models["M_-211"]))
        models["M_-211"]["observables"] = (models["M_-208"]["observables"][0], d1.PAULI_Z4)
        self.assertFalse(d1.p207_phase_fiber(models["M_-211"]))
        with self.assertRaises(d1.Refusal):
            d1.check_proxy_matrix(models)

    def test_rank_does_not_depend_on_the_pairing(self):
        self.assertEqual(d1.audit(lambda E, rho: 0, d1.bell_state())[1], 16)

    def test_side_values(self):
        v = d1.proxy_side_values()
        self.assertEqual(v["quasi_on_psi_minus"], Fraction(-1, 8))
        self.assertEqual(v["quartic_I3_111"], 36)
        self.assertEqual(v["rho_alt_det"], Fraction(-5, 16))

    def test_rival_pairing_differs_and_passes(self):
        pairing, joint, _channel = d1.noisy_born()
        failed, rank = d1.audit(pairing, joint)
        self.assertEqual((failed, rank), ([], 16))
        failed, rank = d1.audit(d1.born_pairing, d1.bell_state())
        self.assertEqual((failed, rank), ([], 16))
        E0, rho0 = d1.complex_effects()[0], d1.complex_states()[0]
        self.assertEqual(d1.born_pairing(E0, rho0), 1)
        self.assertEqual(pairing(E0, rho0), Fraction(5, 9))

    def test_gluing_check_sees_only_the_reduced_state(self):
        # the joint-table check compares marginals with the local pairing on the declared
        # marginal I/2, as described; every unital channel fixes I/2, so even the noiseless
        # Bell table glues with the noisy local pairing
        pairing, _joint, channel = d1.noisy_born()
        failed, _rank = d1.audit(pairing, d1.bell_state())
        self.assertEqual(failed, [])
        half = d1.mscale(d1.g(Fraction(1, 2)), d1.ident(2))
        self.assertEqual(channel(half), half)

    def test_census(self):
        self.assertEqual(d1.j_census(2)[0], 10)
        self.assertEqual(d1.j_census(7)[0], 26)
        self.assertEqual(d1.j_census(0), (0, []))
        with self.assertRaises(d1.Refusal):
            d1.j_census(True)

    def test_refusals(self):
        with self.assertRaises(d1.Refusal):
            d1.kraus_channel([d1.ident(2), d1.PAULI_X])
        with self.assertRaises(d1.Refusal):
            d1.audit(d1.born_pairing, d1.bell_state(), effects=[])
        with self.assertRaises(d1.Refusal):
            d1.audit(d1.born_pairing, d1.bell_state(),
                     states=[d1.mat([[1, 0], [0, -1]])])

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=300)
        self.assertEqual(out.returncode, 0, out.stdout + out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
