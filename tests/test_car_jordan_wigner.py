"""Tests for scripts/check_car_jordan_wigner.py (Jordan-Wigner Clifford families for
n = 1..7 and the parity superselection sectors of the even two-mode algebra).
FINITE_COMPUTATION over Q(i)."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_car_jordan_wigner.py"

spec = importlib.util.spec_from_file_location("check_car_jordan_wigner", SCRIPT)
cj = importlib.util.module_from_spec(spec)
sys.modules["check_car_jordan_wigner"] = cj
spec.loader.exec_module(cj)

RESULTS = {r["case"]: r for r in cj.run_cases()}


class CarJordanWignerCheckTests(unittest.TestCase):
    def test_every_case_ok(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_case_counts(self):
        accept = [r for r in RESULTS.values() if r["expect"] == "accept"]
        refuse = [r for r in RESULTS.values() if r["expect"] == "refuse"]
        self.assertEqual(len(accept), 11)
        self.assertGreaterEqual(len(refuse), 2)
        self.assertEqual(len(refuse), 11)

    def test_volume_squares_and_spans(self):
        for n in range(1, 8):
            d = RESULTS[f"clifford_euclidean_n{n}"]["detail"]
            self.assertEqual(d["volume_square"], -1 if n % 4 in (2, 3) else 1, n)
            self.assertEqual(d["size"], 2 ** (n // 2))
            self.assertEqual(d["span_rank"], 4 ** (n // 2))
            self.assertEqual(d["chirality"], n % 2 == 0)
        self.assertEqual(RESULTS["clifford_minkowski_1_3"]["detail"]["volume_square"], -1)

    def test_superselection_values(self):
        d = RESULTS["superselection_even_two_mode"]["detail"]
        self.assertEqual(d["algebra_dim"], 8)
        self.assertEqual(d["center_dim"], 2)
        self.assertEqual([(b["block_size"], b["multiplicity"]) for b in d["blocks"]],
                         [(2, 1), (2, 1)])

    def test_first_failures(self):
        fam = [cj.pauli_word(w) for w in ("XI", "YI", "IX", "IY")]
        self.assertEqual(cj.first_failure(fam, [1] * 4), (0, 2))
        gammas, metric = cj.euclidean(6)
        self.assertIsNone(cj.first_failure(gammas, metric))
        # swapping X and Y on the first mode keeps a Clifford family
        swapped = [gammas[1], gammas[0]] + gammas[2:]
        self.assertIsNone(cj.first_failure(swapped, metric))
        # a doubled generator fails at its own index pair
        self.assertEqual(cj.first_failure([gammas[0], gammas[0]], [1, 1]), (0, 1))

    def test_metric_sign_matters(self):
        gammas, _ = cj.euclidean(4)
        self.assertEqual(cj.first_failure(gammas, [1, -1, 1, 1]), (1, 1))
        with self.assertRaises(cj.Refusal):
            cj.first_failure(gammas, [1, 2, 1, 1])

    def test_rank_realification(self):
        # (1, i) and (i, -1) are dependent over Q(i) though independent over Q
        v = [cj.g(1), cj.g(0, 1)]
        w = [cj.g(0, 1), cj.g(-1)]
        self.assertEqual(cj.rank_q_i([v, w]), 1)
        self.assertEqual(cj.rank_q_i([v, [cj.g(1), cj.g(0)]]), 2)

    def test_pinching_changes_cross_parity_state(self):
        _, bil, parity, pe, po = cj.two_mode()
        half = cj.g(Fraction(1, 2))
        rho = tuple(tuple(half if i < 2 and j < 2 else cj.ZERO for j in range(4))
                    for i in range(4))
        pinched = cj.pinch(rho, [pe, po])
        self.assertNotEqual(pinched, rho)
        self.assertEqual(pinched[0][1], cj.ZERO)
        self.assertEqual(pinched[0][0], half)
        # the odd generator gamma_3 = Z X does see the coherence; the even gamma_3 gamma_1
        # does not
        gammas, _ = cj.euclidean(4)
        self.assertEqual(cj.trace(cj.mmul(gammas[2], rho)), cj.g(1))
        self.assertEqual(cj.trace(cj.mmul(gammas[2], pinched)), cj.ZERO)
        even = cj.mmul(gammas[2], gammas[0])
        self.assertEqual(cj.trace(cj.mmul(even, rho)), cj.trace(cj.mmul(even, pinched)))

    def test_cli_json(self):
        out = subprocess.run([sys.executable, "-B", str(SCRIPT), "--json"], cwd=ROOT,
                             capture_output=True, text=True, encoding="utf-8", timeout=600)
        self.assertEqual(out.returncode, 0, out.stderr)
        data = json.loads(out.stdout)
        self.assertTrue(data["ok"])
        self.assertEqual(data["label"], "FINITE_COMPUTATION")


if __name__ == "__main__":
    unittest.main()
