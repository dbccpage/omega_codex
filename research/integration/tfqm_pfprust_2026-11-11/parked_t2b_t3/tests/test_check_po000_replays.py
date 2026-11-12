"""Tests for scripts/check_po000_replays.py (PO-000 24 g^2 replays: family floors, counting
constants, certified wrong-variant counterexamples, sharpness probe, observer rank
criterion). FINITE_COMPUTATION."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import time
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_po000_replays.py"

spec = importlib.util.spec_from_file_location("po000_replays", SCRIPT)
po = importlib.util.module_from_spec(spec)
sys.modules["po000_replays"] = po
spec.loader.exec_module(po)

RESULTS = {r["case"]: r for r in po.run_cases()}


class Po000ReplayTests(unittest.TestCase):
    def test_every_case(self):
        for name, r in RESULTS.items():
            with self.subTest(case=name):
                self.assertTrue(r["ok"], r["detail"])

    def test_case_counts(self):
        self.assertEqual(sum(r["expect"] == "accept" for r in RESULTS.values()), 14)
        self.assertEqual(sum(r["expect"] == "refuse" for r in RESULTS.values()), 25)

    def test_receipt_floors(self):
        members, premises = po.receipt_family()
        c = po.certify_family(members, premises, Fraction(1, 64))
        po.verify_family(c)
        self.assertEqual((c["window"], c["poly"], c["site_floor"]),
                         (Fraction(1, 64), Fraction(3, 128), Fraction(3, 256)))

    def test_forged_certificate_refused_by_independent_verifier(self):
        members, premises = po.receipt_family()
        c = po.certify_family(members, premises, Fraction(1, 64))
        with self.assertRaises(po.Refusal):
            po.verify_family(dict(c, edge_floor=c["edge_floor"] * 2))
        d = po.build_defect_certificate(Fraction(1, 40), 1, Fraction(4, 5))
        with self.assertRaisesRegex(po.Refusal, "defect enclosure"):
            po.verify_defect_certificate(dict(d, D=(d["D"][0] - Fraction(1, 10 ** 6), d["D"][0] - Fraction(1, 10 ** 6))))

    def test_defect_verifier_refuses_sign_and_order_forgeries(self):
        d = po.build_defect_certificate(Fraction(1, 40), 1, Fraction(4, 5))
        forged = [dict(d, r=(d["r"][0], Fraction(-1000)), D=(Fraction(0), Fraction(0))),
                  dict(d, omega=(d["omega"][0], Fraction(-100))),
                  dict(d, t=-d["t"]),
                  dict(d, D=(Fraction(0), Fraction(0)))]
        for c in forged:
            with self.assertRaises(po.Refusal):
                po.verify_defect_certificate(c)
        x = po.build_defect_certificate(1, 0, Fraction(1, 100))
        with self.assertRaises(po.Refusal):
            po.verify_defect_certificate(dict(x, D=(Fraction(0), Fraction(0))))

    def test_family_verifier_refuses_forged_refusal_and_bad_members(self):
        members, premises = po.receipt_family()
        good = po.certify_family(members, premises, Fraction(1, 64))
        with self.assertRaisesRegex(po.Refusal, "forged refusal"):
            po.verify_family(dict(good, accepted=False, poly=None, member_bounds=[],
                                  refusals=[("outside_uniform_window", None)]))
        with self.assertRaises(po.Refusal):
            po.verify_family(dict(good, members=[dict(good["members"][0], rates=[])]))
        late = po.certify_family(members, premises, Fraction(1, 32))
        po.verify_family(late)
        with self.assertRaisesRegex(po.Refusal, "do not match"):
            po.verify_family(dict(late, refusals=[("duplicate_system_id", None)]))

    def test_counting_constants(self):
        self.assertEqual(po.counting_constants(2, 2), (2, 8, 24, 48, Fraction(24)))
        self.assertEqual(po.counting_constants(1, 2), (1, 2, 6, 12, Fraction(6)))

    def test_missing_field_violation_and_correct_bound(self):
        t = Fraction(4, 5)
        d = po.verify_defect_certificate(po.build_defect_certificate(Fraction(1, 40), 1, t))
        self.assertTrue(po.check_bound(d, Fraction(1, 20), Fraction(1, 40), t)[2])
        lower, two_sided, violated = po.check_bound(d, Fraction(1, 20), Fraction(41, 40), t)
        self.assertTrue(lower and two_sided and not violated)

    def test_square_projector_refusals(self):
        with self.assertRaises(po.Refusal):
            po.verify_square_projector(po.mat([[1, 0], [0, 2]]), 1)
        self.assertEqual(po.verify_square_projector(po.Zp, 1), (Fraction(2), Fraction(1)))

    def test_sin_uses_der179_pi(self):
        pi = po.ri.pi_interval(12)
        lo, hi = po.sin_interval(pi.lo / 6, pi.hi / 6)
        self.assertTrue(lo <= Fraction(1, 2) <= hi)

    def test_no_floats_in_script(self):
        text = SCRIPT.read_text(encoding="utf-8")
        self.assertNotIn("float(", text)
        self.assertNotIn("** 0.5", text)

    def test_script_exit_and_summary(self):
        t = time.monotonic()
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("39/39 cases ok (14 valid accepted, 25 adversarial refused) "
                      "FINITE_COMPUTATION: PASS", p.stdout)
        self.assertLess(time.monotonic() - t, 30)

    def test_script_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True, text=True,
                           encoding="utf-8", cwd=str(ROOT))
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertTrue(rep["ok"])
        self.assertEqual(len(rep["cases"]), 39)


if __name__ == "__main__":
    unittest.main()
