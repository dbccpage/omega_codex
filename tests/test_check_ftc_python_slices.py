"""Tests for the three finite-to-continuum Python checks (FINITE_COMPUTATION at the stated bounds).

Besides the expected counts, each check is run against a broken variant of its own code;
the broken variant must fail, or the check would not carry the content it claims.
"""
from __future__ import annotations

import importlib.util
import sys
import unittest
from fractions import Fraction as F
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import ftc_rational_intervals as ri  # noqa: E402


def load(name):
    spec = importlib.util.spec_from_file_location(name, ROOT / "scripts" / f"{name}.py")
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


IC = load("check_ftc_interval_calculus")
DD = load("check_ftc_discretization_defect")
NV = load("check_ftc_neville_extrapolation")


class IntervalCalculus(unittest.TestCase):
    def test_passes(self):
        res = IC.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])
        self.assertEqual(res["host_status"], "HOST_VALUE")

    def test_fixed_log_defects(self):
        with self.assertRaises(ValueError):
            ri.ln1p_alternating(F(1, 2), order=1)
        lo, hi = ri.ln1p_alternating(F(-1, 2))
        self.assertLess(lo, hi)
        self.assertTrue(ri.exp_interval(ri.Interval(lo, hi)).contains(F(1, 2)))

    def test_floats_refused(self):
        for bad in (0.1, True):
            with self.assertRaises(TypeError):
                ri.Interval(bad)

    def test_broken_pi_is_caught(self):
        original = ri.pi_interval
        try:
            ri.pi_interval = lambda terms=12: ri.Interval(F(314, 100), F(315, 100) + F(terms, 10 ** 9))
            self.assertFalse(IC.run_checks()["ok"])
        finally:
            ri.pi_interval = original

    def test_broken_exp_is_caught(self):
        original = ri.exp_point
        try:
            ri.exp_point = lambda x, order=20: (lambda b: (b[0], b[0]))(original(x, order))
            self.assertFalse(IC.run_checks()["ok"])
        finally:
            ri.exp_point = original

    def test_shifted_or_narrow_wrong_pi_is_caught(self):
        original = ri.pi_interval
        try:
            for shift in (F(1, 10 ** 4), F(-1, 10 ** 4)):
                ri.pi_interval = lambda terms=12, s=shift: (lambda p: ri.Interval(p.lo + s, p.hi + s))(original(terms))
                self.assertFalse(IC.run_checks()["ok"])
            ri.pi_interval = lambda terms=12: ri.Interval(F(31416, 10000) - F(1, 10 ** 20), F(31416, 10000) + F(1, 10 ** 20))
            self.assertFalse(IC.run_checks()["ok"])
        finally:
            ri.pi_interval = original

    def test_straddling_ln1p_interval(self):
        lo = ri.ln1p_interval(ri.Interval(F(-1, 2), F(1, 2))).lo
        self.assertLessEqual(ri.exp_point(lo, 40)[1], F(1, 2))

    def test_ln_order_validated(self):
        for bad in (0, -1):
            with self.assertRaises(ValueError):
                ri.ln_point(F(3), bad)
        with self.assertRaises(TypeError):
            ri.ln_point(F(3), True)

    def test_round_out_contains(self):
        lo, hi = ri.round_out(F(1, 3), F(2, 3), bits=4)
        self.assertLessEqual(lo, F(1, 3))
        self.assertGreaterEqual(hi, F(2, 3))


class DiscretizationDefect(unittest.TestCase):
    def test_passes(self):
        res = DD.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])

    def test_tight_x_squared(self):
        c = DD.trapezoid(DD.X2, 8, 2)
        self.assertEqual(c.value.lo - F(1, 3), F(1, 384))
        self.assertEqual(c.enclosure.lo, F(1, 3))

    def test_wrong_constant_breaks_check(self):
        original = DD.trapezoid

        def under(f, n, m2, **kw):
            return original(f, n, F(m2) / 4, **kw)
        try:
            DD.trapezoid = under
            self.assertFalse(DD.run_checks()["ok"])
        finally:
            DD.trapezoid = original


    def test_hull_refinement_is_caught(self):
        original = DD.refine

        def hull(coarse, fine):
            original(coarse, fine)
            a, b = coarse.enclosure, fine.enclosure
            return ri.Interval(min(a.lo, b.lo), max(a.hi, b.hi))
        try:
            DD.refine = hull
            self.assertFalse(DD.run_checks()["ok"])
        finally:
            DD.refine = original

    def test_refinement_refuses_different_observables(self):
        # both carriers are valid for their own values (0 and 2); their enclosures meet in {1}
        a = DD.Carrier("A", "value_zero", F(1, 2), ri.Interval(F(-1, 2), F(1, 2)), 1, 1)
        b = DD.Carrier("B", "value_two", F(1, 4), ri.Interval(F(5, 4), F(11, 4)), 1, 1)
        self.assertTrue(a.enclosure.contains(0) and b.enclosure.contains(2))
        self.assertEqual(a.enclosure.intersect(b.enclosure), ri.Interval(1))
        with self.assertRaises(ValueError):
            DD.refine(a, b)
        with self.assertRaises(ValueError):
            DD.Carrier("C", "", F(1, 2), ri.Interval(0), 1, 1)

    def test_different_integrands_are_different_observables(self):
        # review of #43, SK-01: both enclosures are valid; their intersection [1/3, 7/16] misses 1/4
        a, b = DD.trapezoid(DD.X2, 1, 2), DD.trapezoid(DD.X3, 2, 6)
        self.assertTrue(a.enclosure.contains(F(1, 3)) and b.enclosure.contains(F(1, 4)))
        self.assertEqual(a.enclosure.intersect(b.enclosure), ri.Interval(F(1, 3), F(7, 16)))
        self.assertNotEqual(a.observable, b.observable)
        with self.assertRaises(ValueError):
            DD.refine(a, b)
        # the identity is the polynomial, not a label: equal polynomials are one observable
        same = DD.PolynomialIntegral((F(0), 0, 1, 0))
        self.assertEqual(same, DD.X2)
        self.assertEqual(DD.refine(DD.trapezoid(same, 1, 2), DD.trapezoid(DD.X2, 2, 2)).enclosure,
                         DD.trapezoid(DD.X2, 2, 2).enclosure)
        # no default observable, and an anonymous function is not one
        with self.assertRaises(TypeError):
            DD.trapezoid(lambda x: x * x, 4, 2)
        with self.assertRaises(TypeError):
            DD.trapezoid(4, 2)  # pylint: disable=no-value-for-parameter
        with self.assertRaises(TypeError):
            DD.trapezoid("integral_0_1_x2", 4, 2)
        with self.assertRaises(AttributeError):
            DD.X2._coeffs = (0, 0, 0, 1)
        self.assertEqual(DD.X2.exact_value, F(1, 3))
        for bad in ((), (0, 0), "x2"):
            with self.assertRaises((TypeError, ValueError)):
                DD.PolynomialIntegral(bad)
        with self.assertRaises(TypeError):
            DD.PolynomialIntegral((0, 0, 1.0))

    def test_carrier_is_immutable(self):
        # review of #43 (1fd6994), finding 1: retargeting a computed carrier must fail
        a, b = DD.trapezoid(DD.X2, 1, 2), DD.trapezoid(DD.X3, 2, 6)
        with self.assertRaises(ValueError):
            DD.refine(a, b)
        for k, v in (("observable", DD.X3), ("value", ri.Interval(10)), ("spacing", F(1, 2)),
                     ("order", 1), ("constant", F(0)), ("enclosure", ri.Interval(F(1, 4))),
                     ("inputs", None), ("ident", "x"), ("new_field", 1)):
            with self.assertRaises(AttributeError):
                setattr(a, k, v)
        with self.assertRaises(AttributeError):
            del a.value
        self.assertEqual(a, DD.trapezoid(DD.X2, 1, 2))  # unchanged

    def test_guard_bypass_is_caught_by_rederivation(self):
        # past object.__setattr__: x^2 carrier at N = 2 retargeted to x^3 differs from the x^3
        # computation its inputs record (3/8 vs 5/16)
        g = DD.trapezoid(DD.X2, 2, 6)
        object.__setattr__(g, "observable", DD.X3)
        with self.assertRaisesRegex(ValueError, "differs from the computation"):
            DD.refine(DD.trapezoid(DD.X3, 1, 6), g)
        # at N = 1 both rules give 1/2, so the forgery equals trapezoid(X3, 1, 2); M2 = 2 is
        # then refuted for x^3 (f''(1) = 6), and the reviewer's [1/3, 7/16] is still refused
        f = DD.trapezoid(DD.X2, 1, 2)
        object.__setattr__(f, "observable", DD.X3)
        with self.assertRaisesRegex(ValueError, "declaration is false"):
            DD.refine(f, DD.trapezoid(DD.X3, 2, 6))
        h = DD.trapezoid(DD.X2, 4, 2)
        object.__setattr__(h, "inputs", (("n", 4), ("m2", 2), ("m2_source", "oracle")))
        with self.assertRaises(ValueError):
            DD.refine(DD.trapezoid(DD.X2, 2, 2), h)

    def test_certified_m2_bound(self):
        # M2 = sum_{j>=2} j (j - 1) |c_j| bounds |f''| on [0, 1] exactly
        self.assertEqual([p.m2_bound for p in (DD.X2, DD.X3, DD.X4)], [2, 6, 12])
        mixed = DD.X3_MINUS_X2
        self.assertEqual(mixed.m2_bound, 8)
        self.assertEqual(mixed.exact_value, F(-1, 12))
        for i in range(257):
            x = F(i, 256)
            for p in (DD.X2, DD.X3, DD.X4, mixed, DD.PolynomialIntegral((F(1, 3), -2, F(5, 7), -1, F(1, 2)))):
                self.assertLessEqual(abs(p.second_derivative(x)), p.m2_bound)
        for n in range(1, 65):
            c = DD.trapezoid_certified(mixed, n)
            self.assertTrue(c.enclosure.contains(F(-1, 12)))
            self.assertEqual(dict(c.inputs)["m2_source"], "certified")
        chain = [DD.trapezoid_certified(DD.X4, 2 ** k) for k in range(7)]
        for c, d in zip(chain, chain[1:]):
            r = DD.refine(c, d)
            self.assertTrue(r.enclosure.contains(F(1, 5)))
            self.assertEqual(r.evidence, DD.CERTIFIED)
        with self.assertRaises(TypeError):
            DD.trapezoid_certified(lambda x: x, 4)
        with self.assertRaises(TypeError):  # the declared path takes no certification label
            DD.trapezoid(DD.X2, 4, 2, m2_source="certified")  # pylint: disable=unexpected-keyword-arg

    def test_certified_label_cannot_be_manufactured(self):
        # review of #48 (5752992), finding 1: x^2 with M2 = 0 marked certified would enclose only
        # 11/32 at N = 4, missing 1/3; it is refused before any carrier exists
        self.assertEqual(DD._trapezoid_value(DD.X2, 4), F(11, 32))
        with self.assertRaisesRegex(ValueError, "certified_m2_mismatch"):
            DD._trapezoid(DD.X2, 4, 0, "certified")
        with self.assertRaisesRegex(ValueError, "certified_m2_mismatch"):
            DD.Carrier("trapezoid_N4", DD.X2, F(1, 4), ri.Interval(F(11, 32)), 2, 0,
                       inputs=(("n", 4), ("m2", 0), ("m2_source", "certified")))
        with self.assertRaises(ValueError):
            DD._trapezoid(DD.X2, 4, 2, "trust_me")
        self.assertEqual(DD.trapezoid_certified(DD.X2, 4).evidence, DD.CERTIFIED)
        self.assertEqual(DD.trapezoid(DD.X2, 4, 2).evidence, DD.DECLARED)
        # the status cannot be set, and a status forced past the guard is refused by refine
        c = DD.trapezoid(DD.X2, 4, 2)
        with self.assertRaises(AttributeError):
            c.evidence = DD.CERTIFIED
        object.__setattr__(c, "evidence", DD.CERTIFIED)
        with self.assertRaisesRegex(ValueError, "recorded evidence"):
            DD.refine(DD.trapezoid(DD.X2, 2, 2), c)

    def test_handmade_carrier_refinement_is_conditional(self):
        # finding 2: a hand-made carrier is DECLARED; refining with it is never CERTIFIED
        a = DD.trapezoid_certified(DD.X2, 1)
        b = DD.Carrier("fabricated", DD.X2, F(1, 2), ri.Interval(F(1, 2)), 2, 0)
        self.assertEqual((a.evidence, b.evidence), (DD.CERTIFIED, DD.DECLARED))
        r = DD.refine(a, b)
        self.assertEqual(r.enclosure, ri.Interval(F(1, 2)))  # misses 1/3: the declaration is false
        self.assertEqual(r.evidence, DD.DECLARED)
        self.assertEqual(r.conditions, ("fabricated: declared constant C = 0 bounds the defect",))
        self.assertNotEqual(r, r.enclosure)
        with self.assertRaises(AttributeError):
            r.evidence = DD.CERTIFIED
        both = DD.refine(DD.trapezoid_certified(DD.X2, 1), DD.trapezoid_certified(DD.X2, 2))
        self.assertEqual((both.evidence, both.conditions), (DD.CERTIFIED, ()))
        self.assertTrue(both.enclosure.contains(F(1, 3)))
        mixed = DD.refine(DD.trapezoid(DD.X2, 1, 2), DD.trapezoid_certified(DD.X2, 2))
        self.assertEqual((mixed.evidence, len(mixed.conditions)), (DD.DECLARED, 1))

    def test_refuted_declared_m2_is_refused_by_refine(self):
        under = [DD.trapezoid(DD.X2, n, 1) for n in (1, 2)]
        with self.assertRaisesRegex(ValueError, "declaration is false"):
            DD.refine(*under)

    def test_trapezoid_input_contract(self):
        # review of #43, SK-02: refused before arithmetic, not converted to binary approximations
        for n, m2 in ((4, 0.1), (4, True), (True, 2), (4.0, 2), (F(4), 2), ("4", 2)):
            with self.assertRaises(TypeError):
                DD.trapezoid(DD.X2, n, m2)
        for n, m2 in ((0, 2), (-1, 2), (4, -1)):
            with self.assertRaises(ValueError):
                DD.trapezoid(DD.X2, n, m2)
        self.assertEqual(DD.trapezoid(DD.X2, 4, F(1, 10)).constant, F(1, 120))

    def test_label_equality_alone_is_caught(self):
        # a refine that compared repr strings instead of the specification would still pass the
        # names test; make sure the check notices a refine that accepts two integrands
        original = DD.refine

        def admits_any_trapezoid(coarse, fine):
            if isinstance(coarse.observable, DD.PolynomialIntegral) and isinstance(fine.observable, DD.PolynomialIntegral):
                if coarse.spacing <= fine.spacing or coarse.order != fine.order:
                    raise ValueError("shape")
                if not coarse.enclosure.intersects(fine.enclosure):
                    raise ValueError("disjoint")
                return coarse.enclosure.intersect(fine.enclosure)
            return original(coarse, fine)
        try:
            DD.refine = admits_any_trapezoid
            self.assertFalse(DD.run_checks()["ok"])
        finally:
            DD.refine = original

    def test_refinement_ignoring_observables_is_caught(self):
        original = DD.refine

        def blind(coarse, fine):
            if coarse.spacing <= fine.spacing or coarse.order != fine.order:
                raise ValueError("shape")
            if not coarse.enclosure.intersects(fine.enclosure):
                raise ValueError("disjoint")
            return coarse.enclosure.intersect(fine.enclosure)
        try:
            DD.refine = blind
            self.assertFalse(DD.run_checks()["ok"])
        finally:
            DD.refine = original


class Neville(unittest.TestCase):
    def test_passes(self):
        res = NV.run_checks()
        self.assertTrue(res["ok"], res["mismatches"])
        self.assertEqual(res["extraction_status"], "UNCERTIFIED_EXTRACTION_PROXY")

    def test_two_node_formula(self):
        # f + c / L^2 at L = 4, 8: (64 g8 - 16 g4) / 48 = f
        g = lambda l: F(2) + F(5, l * l)
        self.assertEqual(NV.neville_at_zero([4, 8], [g(4), g(8)], 2).value, F(2))

    def test_extraction_keeps_its_status(self):
        # review of #43, ASK-03: a direct caller receives the status, not a bare value
        e = NV.neville_at_zero([4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2)
        self.assertIsInstance(e, NV.Extraction)
        self.assertEqual(e.status, "UNCERTIFIED_EXTRACTION_PROXY")
        self.assertTrue(e.assumptions)
        prov = dict(e.provenance)
        self.assertEqual((prov["method"], prov["p"], prov["lengths"]), ("neville_tableau_at_x0", 2, (4, 8)))
        self.assertNotEqual(e, F(2))  # an Extraction is not its number
        with self.assertRaises(TypeError):
            e + 1  # noqa: B018
        with self.assertRaises(Exception):
            e.status = "CERTIFIED"
        with self.assertRaises(ValueError):
            NV.Extraction(F(2), "CERTIFIED_LIMIT", NV.ASSUMPTIONS, ())
        with self.assertRaises(ValueError):
            NV.Extraction(F(2), NV.STATUS, (), ())
        with self.assertRaises(TypeError):
            NV.Extraction(0.5, NV.STATUS, NV.ASSUMPTIONS, ())
        iv = NV.neville_at_zero([4, 8], [ri.Interval(F(1), F(2)), ri.Interval(F(1), F(2))], 1)
        self.assertEqual(iv.status, NV.STATUS)
        self.assertIsInstance(iv.value, ri.Interval)

    def test_provenance_is_bound(self):
        # review of #43 (1fd6994), finding 4
        e = NV.neville_at_zero([4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2)
        with self.assertRaises(ValueError):
            NV.Extraction(F(2), NV.STATUS, NV.ASSUMPTIONS, ())
        prov = dict(e.provenance)
        for k, v in (("method", "not_neville"), ("script", "fabricated.py"), ("values", (F(999), F(999))),
                     ("p", 1), ("lengths", (4, 9))):
            forged = tuple((key, v if key == k else old) for key, old in e.provenance)
            with self.assertRaises(ValueError, msg=k):
                NV.Extraction(e.value, e.status, e.assumptions, forged)
        with self.assertRaises(ValueError):  # a partial record
            NV.Extraction(e.value, e.status, e.assumptions, e.provenance[:2])
        with self.assertRaises(ValueError):  # a reordered record
            NV.Extraction(e.value, e.status, e.assumptions, tuple(reversed(e.provenance)))
        with self.assertRaises(ValueError):  # the right inputs, another value
            NV.Extraction(F(3), e.status, e.assumptions, e.provenance)
        self.assertEqual(NV.Extraction(e.value, e.status, e.assumptions, e.provenance), e)
        self.assertEqual(prov["values"], (F(2) + F(5, 16), F(2) + F(5, 64)))
        # past the guard, labelled() rechecks the full record against the call
        object.__setattr__(e, "provenance", tuple((k, "fabricated.py" if k == "script" else v)
                                                  for k, v in e.provenance))
        self.assertFalse(NV.labelled(e, [4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2))
        good = NV.neville_at_zero([4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2)
        self.assertTrue(NV.labelled(good, [4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2))
        self.assertFalse(NV.labelled(good, [4, 8], [F(2), F(2)], 2))

    def test_stripped_label_is_caught(self):
        original = NV.neville_at_zero

        def bare(lengths, values, p):
            e = original(lengths, values, p)
            return NV.Extraction(e.value, e.status, ("unspecified",), e.provenance)
        try:
            NV.neville_at_zero = bare
            # review of #48, finding 4: replaced assumptions are refused at construction
            with self.assertRaisesRegex(ValueError, "canonical ASSUMPTIONS"):
                NV.run_checks()
        finally:
            NV.neville_at_zero = original
        e = original([4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2)
        with self.assertRaises(ValueError):
            NV.Extraction(e.value, NV.STATUS, ("This is a certified continuum limit",), e.provenance)

    def test_input_contract(self):
        ok = ([4, 6], [F(1), F(1)])
        for p in (0, -1):
            with self.assertRaises(ValueError):
                NV.neville_at_zero(*ok, p)
        for p in (F(1, 2), 0.5, True, "2"):
            with self.assertRaises(TypeError):
                NV.neville_at_zero(*ok, p)
        with self.assertRaises(ValueError):
            NV.neville_at_zero([4, 6], [F(1), F(1), F(1)], 2)
        with self.assertRaises(ValueError):
            NV.neville_at_zero([4, 6, 8], [F(1), F(1)], 2)
        for v in (0.5, True, "1"):
            with self.assertRaises(TypeError):
                NV.neville_at_zero([4, 6], [F(1), v], 2)
        with self.assertRaises(TypeError):
            NV.neville_at_zero([4.0, 6], [F(1), F(1)], 2)

    def test_wrong_recurrence_is_caught(self):
        original = NV.neville_at_zero

        def wrong(lengths, values, p):
            return original(lengths, values, p + 1) if len(lengths) > 2 else original(lengths, values, p)
        try:
            NV.neville_at_zero = wrong
            self.assertFalse(NV.run_checks()["ok"])
        finally:
            NV.neville_at_zero = original


if __name__ == "__main__":
    unittest.main()
