"""Tests for scripts/check_l1_cochain_classifier.py (exact rational cochain classifier
and weighted-L1 certificate checker). FINITE_COMPUTATION; rational data only."""
from __future__ import annotations

import importlib.util
import json
import subprocess
import sys
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_l1_cochain_classifier.py"
spec = importlib.util.spec_from_file_location("l1_cochain_classifier", SCRIPT)
m = importlib.util.module_from_spec(spec)
sys.modules["l1_cochain_classifier"] = m
spec.loader.exec_module(m)

F = Fraction


def refused(code, fn, *a):
    try:
        fn(*a)
    except m.Refused as e:
        return e.code == code
    return False


class Fixtures(unittest.TestCase):
    def test_unfilled_triangle_closed_nonexact(self):
        r = m.classify_cochain(m.TRI_D0, m.TRI_H, m.TRI_D1_UNFILLED)
        self.assertEqual(r["label"], "CLOSED_NONEXACT")

    def test_filled_triangle_closure_failure(self):
        r = m.classify_cochain(m.TRI_D0, m.TRI_H, m.TRI_D1_FILLED)
        self.assertEqual(r["label"], "CLOSURE_FAILURE")
        self.assertEqual(r["D1h"], [F(1)])

    def test_missing_D1_no_h1_claim(self):
        r = m.classify_cochain(m.TRI_D0, m.TRI_H)
        self.assertEqual(r["label"], "NONEXACT_NO_H1_CLAIM")

    def test_exact_cochain_potential(self):
        r = m.classify_cochain(m.TRI_D0, [1, 2, 3], m.TRI_D1_FILLED)
        self.assertEqual(r["label"], "EXACT")
        self.assertEqual(m._apply(m._mat(m.TRI_D0, "D0"), r["potential"]), [1, 2, 3])

    def test_rational_not_integral(self):
        r = m.classify_cochain([[2]], [1])
        self.assertEqual(r["label"], "EXACT")
        self.assertEqual(r["potential"], [F(1, 2)])
        self.assertTrue(all(p.denominator != 1 for p in r["potential"]))

    def test_triangle_certificate(self):
        r = m.verify_l1_certificate(m.TRI_D0, m.TRI_W, m.TRI_H, [0, 0, 0], m.TRI_Z)
        self.assertEqual((r["status"], r["lower_bound"], r["primal_value"]),
                         ("OPTIMALITY_VERIFIED", 1, 1))

    def test_square_certificate(self):
        r = m.verify_l1_certificate(m.SQ_D0, m.SQ_W, m.SQ_H, m.SQ_X, m.SQ_Z)
        self.assertEqual((r["status"], r["lower_bound"], r["primal_value"]),
                         ("OPTIMALITY_VERIFIED", 3, 3))
        self.assertTrue(r["nonrepairable"])

    def test_fractional_weights(self):
        r = self.cert_tri([F(1, 3)] * 3, m.TRI_H, [0, 0, 0], [F(1, 3), F(1, 3), F(-1, 3)])
        self.assertEqual((r["status"], r["lower_bound"]), ("OPTIMALITY_VERIFIED", F(1, 3)))

    def test_zero_optimum(self):
        r = self.cert_tri(m.TRI_W, [1, 1, 2], [0, 1, 2], [0, 0, 0])
        self.assertEqual((r["status"], r["primal_value"]), ("OPTIMALITY_VERIFIED", 0))
        self.assertFalse(r["nonrepairable"])

    def test_row_swap(self):
        r = m.classify_cochain([[0, 2], [1, 1]], [1, 1])
        self.assertEqual(r["potential"], [F(1, 2), F(1, 2)])

    def cert_tri(self, w, h, x, z):
        return m.verify_l1_certificate(m.TRI_D0, w, h, x, z)

    def test_independent_search_triangle(self):
        self.assertEqual(m._brute_min(m.TRI_D0, m.TRI_W, m.TRI_H, 0, F(3), F(1, 2)), 1)

    def test_independent_search_square(self):
        self.assertEqual(m._brute_min(m.SQ_D0, m.SQ_W, m.SQ_H, 0, F(4), F(1)), 3)


def _rank(rows):
    """Exact rank by elimination (independent of the script's solver)."""
    M = [[F(a) for a in r] for r in rows]
    rank = 0
    for c in range(len(M[0]) if M else 0):
        p = next((i for i in range(rank, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[rank], M[p] = M[p], M[rank]
        for i in range(rank + 1, len(M)):
            if M[i][c] != 0:
                f = M[i][c] / M[rank][c]
                M[i] = [a - f * b for a, b in zip(M[i], M[rank])]
        rank += 1
    return rank


class LargerFixtures(unittest.TestCase):
    """K9 with tied weights and the 6x6 torus grid, with supplied certificates."""

    @classmethod
    def setUpClass(cls):
        cls.k9 = m.k9_instance()
        cls.t6 = m.torus6_instance()

    def test_k9_shape_and_cycle_rank(self):
        D0, w, h = self.k9
        self.assertEqual((len(D0), len(D0[0]), len(w), len(h)), (36, 9, 36, 36))
        self.assertEqual(len(D0) - _rank(D0), 28)
        self.assertEqual(sorted(set(w)), [F(1, 3), F(1, 2), F(1)])

    def test_torus_shape_and_cycle_rank(self):
        D0, w, h = self.t6
        self.assertEqual((len(D0), len(D0[0]), len(w), len(h)), (72, 36, 72, 72))
        self.assertEqual(len(D0) - _rank(D0), 37)
        self.assertEqual(sorted(set(w)), [F(1, 4), F(1, 2)])
        # every vertex has two outgoing and two incoming edges
        for v in range(36):
            col = [row[v] for row in D0]
            self.assertEqual((col.count(-1), col.count(1)), (2, 2))

    def test_k9_certificate(self):
        D0, w, h = self.k9
        r = m.verify_l1_certificate(D0, w, h, m.K9_X, m.K9_Z)
        self.assertEqual((r["status"], r["lower_bound"], r["primal_value"]),
                         ("OPTIMALITY_VERIFIED", F(61, 12), F(61, 12)))
        # the zero potential is optimal here: the optimum is the weighted L1 norm of h
        self.assertEqual(sum(a * abs(b) for a, b in zip(w, h)), F(61, 12))

    def test_torus_certificate(self):
        D0, w, h = self.t6
        r = m.verify_l1_certificate(D0, w, h, m.TORUS6_X, m.TORUS6_Z)
        self.assertEqual((r["status"], r["lower_bound"], r["primal_value"]),
                         ("OPTIMALITY_VERIFIED", F(29, 20), F(29, 20)))
        self.assertTrue(r["nonrepairable"])

    def test_torus_zero_potential_is_not_optimal(self):
        D0, w, h = self.t6
        r = m.verify_l1_certificate(D0, w, h, [0] * 36, m.TORUS6_Z)
        self.assertEqual((r["status"], r["lower_bound"], r["primal_value"]),
                         ("NONREPAIRABLE", F(29, 20), F(8, 5)))

    def test_no_2cells_classification(self):
        for D0, _, h in (self.k9, self.t6):
            self.assertEqual(m.classify_cochain(D0, h, [])["label"], "CLOSED_NONEXACT")
            self.assertEqual(m.classify_cochain(D0, h)["label"], "NONEXACT_NO_H1_CLAIM")

    def test_k9_dual_moved_inside_box_is_refused(self):
        D0, w, h = self.k9
        z = list(m.K9_Z)
        self.assertEqual((z[2], w[2]), (F(1, 6), F(1, 3)))
        z[2] = F(1, 3)
        self.assertTrue(refused("NOT_ANNIHILATOR", m.verify_l1_certificate,
                                D0, w, h, m.K9_X, z))

    def test_torus_doubled_dual_is_refused_by_the_box_only(self):
        D0, w, h = self.t6
        z = [2 * a for a in m.TORUS6_Z]
        self.assertFalse(any(m._apply_t(m._mat(D0, "D0"), z, 36)))
        self.assertTrue(refused("DUAL_OUT_OF_BOX", m.verify_l1_certificate,
                                D0, w, h, m.TORUS6_X, z))

    def test_k9_untied_weights_break_the_certificate(self):
        D0, w, h = self.k9
        self.assertTrue(refused("DUAL_OUT_OF_BOX", m.verify_l1_certificate,
                                D0, [F(1, 3)] * 36, h, m.K9_X, m.K9_Z))

    def test_every_single_entry_move_of_the_k9_dual_is_refused(self):
        """Moving any one dual entry by 1/12 either leaves the box or breaks D0^T z = 0."""
        D0, w, h = self.k9
        for e in range(36):
            for step in (F(1, 12), F(-1, 12)):
                z = list(m.K9_Z)
                z[e] += step
                with self.assertRaises(m.Refused) as c:
                    m.verify_l1_certificate(D0, w, h, m.K9_X, z)
                self.assertIn(c.exception.code, ("NOT_ANNIHILATOR", "DUAL_OUT_OF_BOX"))

    def test_optima_against_the_repository_exact_solver(self):
        """Cross-check against the solver that produced the certificate literals
        (code/python/src/wdp). It is independent of the checker in the script, not of
        the literals; the check that does not depend on any solver is weak duality in
        verify_l1_certificate. An import failure is a test failure, not a skip."""
        src = ROOT / "code/python/src"
        sys.path.insert(0, str(src))
        try:
            from wdp.cochains import FiniteComplex
            from wdp.obstruction import exact_quotient_l1
        finally:
            sys.path.remove(str(src))
        for (D0, w, h), optimum in ((self.k9, F(61, 12)), (self.t6, F(29, 20))):
            edges = tuple((row.index(-1), row.index(1)) for row in D0)
            res = exact_quotient_l1(FiniteComplex(tuple(range(len(D0[0]))), edges), h, w)
            self.assertEqual(res.value.value, optimum)


class Controls(unittest.TestCase):
    def cert(self, **kw):
        a = dict(D0=m.TRI_D0, w=m.TRI_W, h=m.TRI_H, x=[0, 0, 0], z=m.TRI_Z)
        a.update(kw)
        return m.verify_l1_certificate(a["D0"], a["w"], a["h"], a["x"], a["z"])

    def test_wrong_annihilator(self):
        try:
            self.cert(z=[1, 0, 0])
            self.fail("accepted")
        except m.Refused as e:
            self.assertEqual(e.code, "NOT_ANNIHILATOR")

    def test_dual_outside_box(self):
        with self.assertRaises(m.Refused) as c:
            self.cert(z=[2, 2, -2])
        self.assertEqual(c.exception.code, "DUAL_OUT_OF_BOX")

    def test_nonmatching_primal_gives_nonrepairable_not_optimal(self):
        r = self.cert(x=[1, 0, 0])
        self.assertEqual(r["status"], "NONREPAIRABLE")
        self.assertEqual((r["lower_bound"], r["primal_value"]), (1, 3))

    def test_zero_bound_not_nonrepairable(self):
        r = self.cert(z=[0, 0, 0])
        self.assertEqual(r["status"], "LOWER_BOUND_ONLY")
        self.assertFalse(r["nonrepairable"])

    def test_negative_bound_not_nonrepairable(self):
        r = self.cert(z=[-1, -1, 1])
        self.assertEqual((r["status"], r["lower_bound"]), ("LOWER_BOUND_ONLY", -1))
        self.assertFalse(r["nonrepairable"])

    def test_zero_weight_with_zero_dual(self):
        with self.assertRaises(m.Refused) as c:
            self.cert(w=[1, 0, 1], z=[0, 0, 0])
        self.assertEqual(c.exception.code, "BAD_WEIGHT")

    def test_shape_refusals(self):
        with self.assertRaises(m.Refused) as c:
            self.cert(z=[1, 1])
        self.assertEqual(c.exception.code, "SHAPE")
        with self.assertRaises(m.Refused) as c:
            m.classify_cochain([[1, 0], [1]], [1, 1])
        self.assertEqual(c.exception.code, "SHAPE")
        with self.assertRaises(m.Refused) as c:
            m.classify_cochain(m.TRI_D0, [1, 0])
        self.assertEqual(c.exception.code, "SHAPE")

    def test_string_entry_refused(self):
        with self.assertRaises(m.Refused) as c:
            m.classify_cochain([["1/3"]], [1])
        self.assertEqual(c.exception.code, "BAD_ENTRY")

    def test_zero_weight(self):
        with self.assertRaises(m.Refused) as c:
            self.cert(w=[1, 0, 1])
        self.assertEqual(c.exception.code, "BAD_WEIGHT")

    def test_negative_weight(self):
        with self.assertRaises(m.Refused) as c:
            self.cert(w=[1, -1, 1])
        self.assertEqual(c.exception.code, "BAD_WEIGHT")

    def test_float_refused_everywhere(self):
        for kw in ({"z": [1.0, 1, -1]}, {"w": [1, 1.0, 1]}, {"h": [1.0, 0, 0]},
                   {"x": [0, 0.0, 0]}, {"D0": [[-1, 1.0, 0], [0, -1, 1], [-1, 0, 1]]}):
            with self.assertRaises(m.Refused) as c:
                self.cert(**kw)
            self.assertEqual(c.exception.code, "FLOAT_INPUT")
        with self.assertRaises(m.Refused):
            m.classify_cochain(m.TRI_D0, [1, 0.5, 0])
        with self.assertRaises(m.Refused):
            m.classify_cochain(m.TRI_D0, [True, 0, 0])

    def test_D1_not_a_complex(self):
        with self.assertRaises(m.Refused) as c:
            m.classify_cochain(m.TRI_D0, m.TRI_H, [[1, 0, 0]])
        self.assertEqual(c.exception.code, "NOT_A_COMPLEX")

    def test_forged_potential(self):
        with self.assertRaises(m.Refused) as c:
            m.check_potential(m.TRI_D0, [1, 2, 3], [0, 1, 2])
        self.assertEqual(c.exception.code, "FORGED_POTENTIAL")
        self.assertTrue(m.check_potential(m.TRI_D0, [1, 2, 3], [0, 1, 3]))


class Script(unittest.TestCase):
    def test_every_case_ok(self):
        res = m.run_all()
        self.assertGreaterEqual(len(res), 20)
        self.assertTrue(all(r["ok"] for r in res), [r for r in res if not r["ok"]])

    def test_subprocess_exit_and_summary(self):
        p = subprocess.run([sys.executable, str(SCRIPT)], capture_output=True,
                           text=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0, p.stdout + p.stderr)
        self.assertIn("SUMMARY: 17/17 valid controls accepted, 19/19 adversarial controls",
                      p.stdout)
        self.assertTrue(p.stdout.strip().endswith("PASS"))

    def test_subprocess_json(self):
        p = subprocess.run([sys.executable, str(SCRIPT), "--json"], capture_output=True,
                           text=True, encoding="utf-8")
        self.assertEqual(p.returncode, 0)
        rep = json.loads(p.stdout)
        self.assertEqual(rep["summary"]["failed"], [])


if __name__ == "__main__":
    unittest.main()
