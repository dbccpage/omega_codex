#!/usr/bin/env python3
"""Discretization defect carriers: Result(a) = value + E(a) with |E(a)| <= C a^p.

What is computed (exact rationals throughout).
 1. Carriers. A carrier holds a discrete value (an interval), a spacing a > 0, an order
    p >= 1, a declared constant C >= 0 and a declared observable (a non-empty name for the
    one exact value the carrier is about); its continuum enclosure is the discrete interval
    widened by C a^p. Mesh refinement takes a coarse and a finer carrier of the same order
    and the same declared observable, requires the two enclosures to meet and returns their
    intersection. The observable is the common-referent premise of refinement_encloses
    (the same x in both enclosures): two valid carriers of different values, e.g. [-1, 1]
    about 0 and [1, 3] about 2, meet in {1}, which contains neither value, so refinement
    refuses carriers whose declared observables differ. Equal names are a declaration, not
    a proof that the two carriers concern the same quantity. The trapezoid carriers do not use
    names: their observable is a PolynomialIntegral, an immutable specification of the
    integrand by its exact coefficients, and the rule evaluates that polynomial, so two
    trapezoid carriers have equal observables exactly when they integrate the same polynomial.
    A carrier is immutable (every field and its enclosure are fixed at construction), and a
    solver-made carrier records the inputs it was computed from; refine re-derives it from
    them and refuses a carrier that differs, or whose declared M2 is below |f''| at a grid point.
    Each carrier has a computed evidence status: CERTIFIED only when made by
    trapezoid_certified (M2 is the polynomial's own bound), DECLARED otherwise, including every
    hand-made carrier. refine returns a Refined (enclosure, evidence, conditions) whose evidence
    is the weaker of its two inputs; a refinement with a DECLARED input is conditional on the
    declared constants it lists, not an established enclosure.
 2. Trapezoid rule on [0, 1], C = M2 / 12 with M2 a declared bound on |f''|. The observable is
    mandatory and must be a PolynomialIntegral (an anonymous function carries no identity and
    is refused); n must be an int >= 1 and M2 exact and non-negative, so a float or a bool is
    refused before any arithmetic. trapezoid_certified uses M2 = sum_{j>=2} j (j-1) |c_j|, a
    bound on |f''| over [0, 1] since 0 <= x^(j-2) <= 1 there, so its constant is computed, not
    declared; it encloses the exact integral for N = 1..64 on x^2, x^3, x^4 and x^3 - x^2.
    - f(x) = x^2, M2 = 2: the error T_N - 1/3 equals h^2 / 6 = (M2 / 12) h^2 exactly for
      every N = 1..64, so the enclosure contains 1/3 and is tight (1/3 is its lower end).
    - f(x) = x^3, M2 = 6: the error equals h^2 / 4 (Euler-Maclaurin: (h^2/12)(f'(1) - f'(0)),
      f''' constant), inside the bound h^2 / 2; the enclosure contains 1/4 for N = 1..64.
    - f(x) = x^4, M2 = 12: the enclosure contains 1/5 for N = 1..64.
    Mesh refinement over N = 1, 2, 4, ..., 64 returns exactly the finer enclosure (the
    intersection, not a hull), whose lower end is 1/3, and the defect bound shrinks by 4 at
    each halving (order 2, a property of C a^p itself).

Negative cases, each must be refused:
 - an understated constant (M2 = 1 for x^2) makes every enclosure miss 1/3;
 - with that constant, refinement from N = 1 to N = 4 finds disjoint enclosures and raises;
 - a non-positive spacing, an order 0, a negative constant, and a "coarse" carrier finer
   than the "fine" one each raise ValueError;
 - carriers of different orders cannot be refined together;
 - carriers of different declared observables cannot be refined together (the [-1, 1] and
   [1, 3] pair above), and an empty or non-string observable raises;
 - trapezoid carriers of x^2 at N = 1 and of x^3 at N = 2 are each valid and meet in
   [1/3, 7/16], which misses 1/4: refinement refuses them as two observables;
 - an anonymous integrand, M2 = 0.1, n = True, n = 4.0 and n = 0 are refused;
 - setting or deleting any carrier field raises AttributeError (9 attempts); a carrier
   retargeted past that guard, a hand-made carrier claiming trapezoid inputs, and a declared
   M2 relabelled as certified are refused;
 - a false M2 labelled certified (x^2, M2 = 0) is refused before a carrier exists, and the
   declared trapezoid() takes no certification label;
 - a hand-made constant-0 carrier refined against a certified one gives [1/2, 1/2], which
   misses 1/3, and is reported DECLARED with that condition, never CERTIFIED.

Source: atlas/finite_to_continuum/code/discretization_defect.py (carrier, mesh refinement,
trapezoid solver). Not carried: Discrete1DHamiltonianSolver, whose O(a^4) remainder
(omega/2)(omega a)^4/100 and dispersion formula have no derivation in the file; the
is_contractive flag and the receipt digest, which the source records but never enforces.

Bound: N in 1..64 and the three polynomials listed.

A pass shows: on the listed cases, the defect algebra is sound when the declared constant is a
true bound (the general implication is carrier_encloses in FiniteToContinuum.EnclosureAlgebra),
and is refused or wrong when it is not. A pass does not show: that a declared constant is
true for any other observable (OWED: declared regularity), or any continuum limit.
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ftc_rational_intervals as ri  # noqa: E402

LABEL = "FINITE_COMPUTATION"
BOUND = ("trapezoid N = 1..64 on x^2, x^3, x^4, and x^3 - x^2 with certified M2; "
         "refinement chain N = 1, 2, 4, ..., 64")


CERTIFIED = "CERTIFIED"
DECLARED = "DECLARED"


class Carrier:
    """An immutable defect carrier. Every field, the enclosure and evidence included, is fixed at
    construction.

    evidence is computed, never passed. A carrier whose inputs record a trapezoid computation is
    checked against that computation at construction, and a mismatch raises. It is CERTIFIED
    only when that computation used the polynomial's own M2 bound (trapezoid_certified). Every
    other carrier is DECLARED: its enclosure holds only if its declared constant is true, which
    nothing here establishes (OWED: declared regularity).
    """

    __slots__ = ("ident", "observable", "spacing", "value", "order", "constant", "inputs",
                 "enclosure", "evidence")

    def __init__(self, ident, observable, spacing, value, order, constant, inputs=None):
        if isinstance(observable, PolynomialIntegral):
            pass
        elif not isinstance(observable, str) or not observable:
            raise ValueError("observable must be a PolynomialIntegral or a non-empty declared name")
        spacing = ri.exact(spacing, "spacing")
        constant = ri.exact(constant, "constant")
        order = ri.exact_int(order, "order")
        if spacing <= 0:
            raise ValueError("spacing must be positive")
        if order < 1:
            raise ValueError("order must be >= 1")
        if constant < 0:
            raise ValueError("constant must be non-negative")
        if not isinstance(value, ri.Interval):
            raise TypeError("value must be an Interval")
        if inputs is not None:
            inputs = tuple(inputs)
        evidence = _evidence(ident, observable, spacing, value, order, constant, inputs)
        b = constant * spacing ** order
        for k, v in (("ident", ident), ("observable", observable), ("spacing", spacing),
                     ("value", value), ("order", order), ("constant", constant), ("inputs", inputs),
                     ("enclosure", ri.Interval(value.lo - b, value.hi + b)), ("evidence", evidence)):
            object.__setattr__(self, k, v)

    def __setattr__(self, name, value):
        raise AttributeError("Carrier is immutable")

    def __delattr__(self, name):
        raise AttributeError("Carrier is immutable")

    @property
    def defect_bound(self):
        return self.constant * self.spacing ** self.order

    def _fields(self):
        return tuple(getattr(self, k) for k in self.__slots__)

    def __eq__(self, other):
        return isinstance(other, Carrier) and self._fields() == other._fields()

    def __hash__(self):
        return hash(self._fields())


def _trapezoid_value(f, n):
    h = F(1, n)
    return h * ((f(F(0)) + f(F(1))) / 2 + sum(f(F(i, n)) for i in range(1, n)))


def _evidence(ident, observable, spacing, value, order, constant, inputs):
    """CERTIFIED or DECLARED; raises ValueError if recorded inputs do not reproduce the fields."""
    if inputs is None:
        return DECLARED
    if not isinstance(observable, PolynomialIntegral):
        raise ValueError(f"{ident}: recorded inputs without a computable observable")
    try:
        args = dict(inputs)
    except (TypeError, ValueError):
        raise ValueError(f"{ident}: inputs must be (key, value) pairs") from None
    if tuple(k for k, _ in inputs) != ("n", "m2", "m2_source"):
        raise ValueError(f"{ident}: inputs must be exactly n, m2 and m2_source")
    n, m2, source = ri.exact_int(args["n"], "n"), ri.exact(args["m2"], "m2"), args["m2_source"]
    if n < 1 or m2 < 0:
        raise ValueError(f"{ident}: recorded n or m2 out of range")
    if source == "certified":
        if m2 != observable.m2_bound:
            raise ValueError(f"{ident}: certified_m2_mismatch: M2 {m2} is not the bound "
                             f"{observable.m2_bound} of its polynomial")
    elif source != "declared":
        raise ValueError(f"{ident}: unknown m2_source {source!r}")
    if (ident, spacing, value, order, constant) != (f"trapezoid_N{n}", F(1, n),
                                                    ri.Interval(_trapezoid_value(observable, n)), 2, m2 / 12):
        raise ValueError(f"{ident}: carrier differs from the computation its inputs record")
    return CERTIFIED if source == "certified" else DECLARED


def rederived(c):
    """Re-run the construction check on a carrier (it may have been altered past the guard)."""
    evidence = _evidence(c.ident, c.observable, c.spacing, c.value, c.order, c.constant, c.inputs)
    if evidence != c.evidence:
        raise ValueError(f"{c.ident}: recorded evidence {c.evidence!r} is not {evidence!r}")
    b = c.constant * c.spacing ** c.order
    if c.enclosure != ri.Interval(c.value.lo - b, c.value.hi + b):
        raise ValueError(f"{c.ident}: enclosure is not value widened by C a^p")
    if c.inputs is not None and dict(c.inputs)["m2_source"] == "declared" \
            and c.constant * 12 < c.observable.m2_refuting_floor:
        raise ValueError(f"{c.ident}: declared M2 {c.constant * 12} is below |f''| at a grid point "
                         f"({c.observable.m2_refuting_floor}): the declaration is false")
    return c


class Refined:
    """The result of a mesh refinement: an enclosure and the weaker evidence of its two inputs.

    CERTIFIED only if both carriers are CERTIFIED; otherwise DECLARED, i.e. conditional on the
    declared constants, which are listed in conditions. Immutable; not equal to an Interval.
    """

    __slots__ = ("enclosure", "evidence", "conditions")

    def __init__(self, enclosure, coarse, fine):
        if not isinstance(enclosure, ri.Interval):
            raise TypeError("enclosure must be an Interval")
        conditions = tuple(f"{c.ident}: declared constant C = {c.constant} bounds the defect"
                           for c in (coarse, fine) if c.evidence != CERTIFIED)
        for k, v in (("enclosure", enclosure), ("evidence", DECLARED if conditions else CERTIFIED),
                     ("conditions", conditions)):
            object.__setattr__(self, k, v)

    def __setattr__(self, name, value):
        raise AttributeError("Refined is immutable")

    def __eq__(self, other):
        return isinstance(other, Refined) and (self.enclosure, self.evidence, self.conditions) == \
            (other.enclosure, other.evidence, other.conditions)

    __hash__ = None

    def __repr__(self):
        return f"Refined({self.enclosure!r}, {self.evidence})"


def refine(coarse, fine):
    rederived(coarse)
    rederived(fine)
    if coarse.observable != fine.observable:
        raise ValueError("carriers declare different observables: no common referent")
    if coarse.spacing <= fine.spacing:
        raise ValueError("coarse spacing must exceed fine spacing")
    if coarse.order != fine.order:
        raise ValueError("orders differ")
    if not coarse.enclosure.intersects(fine.enclosure):
        raise ValueError("enclosures are disjoint: the declared constant is too small")
    return Refined(coarse.enclosure.intersect(fine.enclosure), coarse, fine)


class PolynomialIntegral:
    """The observable: the integral over [0, 1] of the polynomial sum_j c_j x^j.

    The integrand is the identity. Coefficients are exact and trailing zeros are dropped, so two
    specifications are equal exactly when they denote the same polynomial; the object is
    immutable and hashable. The trapezoid rule evaluates this polynomial, so a carrier it returns
    cannot be about a different integrand than the one named.
    """

    __slots__ = ("_coeffs",)

    def __init__(self, coeffs):
        if isinstance(coeffs, (str, bytes)):
            raise TypeError("coeffs must be a sequence of exact numbers")
        cs = [ri.exact(c, "coefficient") for c in coeffs]
        while cs and cs[-1] == 0:
            cs.pop()
        if not cs:
            raise ValueError("the zero polynomial is not an observable here")
        object.__setattr__(self, "_coeffs", tuple(cs))

    def __setattr__(self, name, value):
        raise AttributeError("PolynomialIntegral is immutable")

    @property
    def coeffs(self):
        return self._coeffs

    def __call__(self, x):
        x = ri.exact(x, "x")
        acc = F(0)
        for c in reversed(self._coeffs):
            acc = acc * x + c
        return acc

    @property
    def m2_bound(self):
        """A certified bound on |f''| over [0, 1]: sum_{j >= 2} j (j - 1) |c_j|.

        f''(x) = sum_{j >= 2} j (j - 1) c_j x^(j - 2) and 0 <= x^(j - 2) <= 1 on [0, 1], so the
        triangle inequality gives |f''(x)| <= this sum. Exact; it may exceed sup |f''|.
        """
        return sum((F(j * (j - 1)) * abs(c) for j, c in enumerate(self._coeffs) if j >= 2), F(0))

    def second_derivative(self, x):
        x = ri.exact(x, "x")
        acc = F(0)
        for j in range(len(self._coeffs) - 1, 1, -1):
            acc = acc * x + j * (j - 1) * self._coeffs[j]
        return acc

    @property
    def m2_refuting_floor(self):
        """max |f''| over x = 0, 1/8, ..., 1: a lower bound on sup |f''|, so a smaller M2 is false."""
        return max(abs(self.second_derivative(F(i, 8))) for i in range(9))

    @property
    def exact_value(self):
        return sum(c / (j + 1) for j, c in enumerate(self._coeffs))

    def __eq__(self, other):
        return isinstance(other, PolynomialIntegral) and self._coeffs == other._coeffs

    def __hash__(self):
        return hash(("PolynomialIntegral", self._coeffs))

    def __repr__(self):
        return "integral_0_1(" + ", ".join(str(c) for c in self._coeffs) + ")"


def _trapezoid(observable, n, m2, m2_source):
    if not isinstance(observable, PolynomialIntegral):
        raise TypeError("observable must be a PolynomialIntegral (the integrand is the identity)")
    n = ri.exact_int(n, "n")
    m2 = ri.exact(m2, "m2")
    if n < 1:
        raise ValueError("n must be >= 1")
    if m2 < 0:
        raise ValueError("m2 must be non-negative")
    return Carrier(f"trapezoid_N{n}", observable, F(1, n), ri.Interval(_trapezoid_value(observable, n)),
                   2, m2 / 12, inputs=(("n", n), ("m2", m2), ("m2_source", m2_source)))


def trapezoid(observable, n, m2):
    """DECLARED trapezoid carrier for a PolynomialIntegral; n panels (an int >= 1), M2 a declared
    exact bound on |f''|. There is no way to mark a declared M2 as certified here."""
    return _trapezoid(observable, n, m2, "declared")


def trapezoid_certified(observable, n):
    """CERTIFIED trapezoid carrier: M2 is the polynomial's own bound, never a caller's value.
    The only public path to a CERTIFIED carrier."""
    if not isinstance(observable, PolynomialIntegral):
        raise TypeError("observable must be a PolynomialIntegral (the integrand is the identity)")
    return _trapezoid(observable, n, observable.m2_bound, "certified")


X2 = PolynomialIntegral((0, 0, 1))
X3 = PolynomialIntegral((0, 0, 0, 1))
X4 = PolynomialIntegral((0, 0, 0, 0, 1))
X3_MINUS_X2 = PolynomialIntegral((0, 0, -1, 1))  # f'' = 6x - 2, sup |f''| = 4, certified M2 = 8
CASES = {
    "x2": (X2, F(1, 3), 2),
    "x3": (X3, F(1, 4), 6),
    "x4": (X4, F(1, 5), 12),
}

EXPECTED = {
    "x2_contained": 64, "x3_contained": 64, "x4_contained": 64,
    "x2_tight": 64, "x3_error_is_h2_over_4": 64,
    "refinement_steps": 6, "refinement_keeps_value": 6, "defect_ratio_4": 6,
    "understated_misses": 64,
    "carrier_mutations_refused": 9,
    "certified_m2_equals_declared": 3, "certified_contained": 256,
    "certified_refinements": 6, "declared_refinements_conditional": 7,
    "refused_claims": 21,
}


def run_checks(expected=EXPECTED):
    counts = {}
    for name, (f, exact_value, m2) in CASES.items():
        assert f.exact_value == exact_value
        carriers = [trapezoid(f, n, m2) for n in range(1, 65)]
        counts[f"{name}_contained"] = sum(1 for c in carriers if c.enclosure.contains(exact_value))
        if name == "x2":
            counts["x2_tight"] = sum(1 for c in carriers
                                     if c.value.lo - exact_value == c.spacing ** 2 / 6
                                     and c.enclosure.lo == exact_value)
        if name == "x3":
            counts["x3_error_is_h2_over_4"] = sum(1 for c in carriers
                                                  if c.value.lo - exact_value == c.spacing ** 2 / 4)
    chain = [trapezoid(X2, 2 ** k, 2) for k in range(7)]
    steps = keeps = ratio = 0
    for c, d in zip(chain, chain[1:]):
        try:
            r = refine(c, d)
        except ValueError:
            continue
        steps += 1
        # the fine enclosure lies inside the coarse one here, so the refined interval must be
        # exactly the fine enclosure, with lower end 1/3 (a hull or a superset fails this)
        keeps += isinstance(r, Refined) and r.enclosure == d.enclosure and r.enclosure.lo == F(1, 3)
        ratio += c.defect_bound == 4 * d.defect_bound
    counts.update(refinement_steps=steps, refinement_keeps_value=keeps, defect_ratio_4=ratio)
    under = [trapezoid(X2, n, 1) for n in range(1, 65)]
    counts["understated_misses"] = sum(1 for c in under if not c.enclosure.contains(F(1, 3)))
    refused = 0
    try:
        refine(under[0], under[3])
    except ValueError:
        refused += 1
    for args in (("bad", "o", 0, ri.Interval(0), 2, 1), ("bad", "o", 1, ri.Interval(0), 0, 1),
                 ("bad", "o", 1, ri.Interval(0), 2, -1), ("bad", "", 1, ri.Interval(0), 2, 1)):
        try:
            Carrier(*args)
        except ValueError:
            refused += 1
    try:
        refine(chain[3], chain[1])
    except ValueError:
        refused += 1
    try:
        refine(Carrier("p1", "o", F(1, 2), ri.Interval(0), 1, 1), Carrier("p2", "o", F(1, 4), ri.Interval(0), 2, 1))
    except ValueError:
        refused += 1
    try:
        Carrier("float", "o", 0.5, ri.Interval(0), 2, 1)
    except TypeError:
        refused += 1
    # two valid carriers of different values (0 in [-1, 1], 2 in [1, 3]) meet in {1}
    a = Carrier("A", "value_zero", F(1, 2), ri.Interval(F(-1, 2), F(1, 2)), 1, 1)
    b = Carrier("B", "value_two", F(1, 4), ri.Interval(F(5, 4), F(11, 4)), 1, 1)
    assert a.enclosure == ri.Interval(-1, 1) and b.enclosure == ri.Interval(1, 3)
    try:
        refine(a, b)
    except ValueError:
        refused += 1
    try:
        refine(chain[1], trapezoid(X3, 4, 6))
    except ValueError:
        refused += 1
    # review of #43, SK-01: x^2 at N = 1 and x^3 at N = 2 are each valid ([1/3, 2/3] holds 1/3,
    # [3/16, 7/16] holds 1/4) and meet in [1/3, 7/16], which misses 1/4; they are two observables
    sq, cu = trapezoid(X2, 1, 2), trapezoid(X3, 2, 6)
    if (sq.enclosure.intersects(cu.enclosure)
            and sq.enclosure.intersect(cu.enclosure) == ri.Interval(F(1, 3), F(7, 16))):
        try:
            refine(sq, cu)
        except ValueError:
            refused += 1
    try:
        trapezoid(lambda x: x * x, 4, 2)  # an anonymous integrand carries no identity
    except TypeError:
        refused += 1
    # SK-02: floats and bools are refused before any arithmetic
    for bad_n, bad_m2, exc in ((4, 0.1, TypeError), (True, 2, TypeError), (4.0, 2, TypeError),
                               (0, 2, ValueError)):
        try:
            trapezoid(X2, bad_n, bad_m2)
        except exc:
            refused += 1
    # review of #43 (1fd6994), finding 1: a carrier is immutable, every field and the enclosure
    probe = trapezoid(X2, 1, 2)
    mutated = 0
    for k, v in (("ident", "x"), ("observable", X3), ("spacing", F(1, 2)), ("value", ri.Interval(10)),
                 ("order", 1), ("constant", F(0)), ("inputs", None), ("enclosure", ri.Interval(F(1, 4)))):
        try:
            setattr(probe, k, v)
        except AttributeError:
            mutated += 1
    try:
        del probe.observable
    except AttributeError:
        mutated += 1
    counts["carrier_mutations_refused"] = mutated
    # even past the guard (object.__setattr__), refine re-derives the carrier from its inputs.
    # At N = 1 the x^2 and x^3 trapezoid values coincide (1/2), so the retargeted carrier equals
    # trapezoid(X3, 1, 2); what refuses it is that M2 = 2 is refuted for x^3 (f''(1) = 6)
    forged = trapezoid(X2, 1, 2)
    object.__setattr__(forged, "observable", X3)
    try:
        refine(forged, trapezoid(X3, 2, 6))
    except ValueError:
        refused += 1
    # a hand-made carrier claiming trapezoid inputs it was not computed from
    try:
        refine(Carrier("trapezoid_N1", X2, 1, ri.Interval(F(1, 3)), 2, F(1, 6),
                       inputs=(("n", 1), ("m2", 2), ("m2_source", "declared"))), trapezoid(X2, 2, 2))
    except ValueError:
        refused += 1
    # a declared M2 relabelled as certified
    try:
        refine(Carrier("trapezoid_N1", X3, 1, trapezoid(X3, 1, 1).value, 2, F(1, 12),
                       inputs=(("n", 1), ("m2", 1), ("m2_source", "certified"))), trapezoid_certified(X3, 2))
    except ValueError:
        refused += 1
    # review of #48 (5752992), finding 1: "certified" cannot be a caller's label. A false M2
    # marked certified (x^2 with M2 = 0 at N = 4 would enclose only 11/32, missing 1/3) is
    # refused before any carrier exists, and the declared path takes no m2_source at all
    try:
        _trapezoid(X2, 4, 0, "certified")
    except ValueError:
        refused += 1
    try:
        trapezoid(X2, 4, 0, m2_source="certified")  # pylint: disable=unexpected-keyword-arg
    except TypeError:
        refused += 1
    counts["refused_claims"] = refused
    # finding 2: a refinement is CERTIFIED only if both carriers are; the declared chain, and a
    # hand-made constant-0 carrier [1/2, 1/2] refined against a certified one, stay conditional
    def attempt(c, d):
        try:
            r = refine(c, d)
        except ValueError:
            return None
        return r if isinstance(r, Refined) else None

    cert_chain = [trapezoid_certified(X4, 2 ** k) for k in range(7)]
    counts["certified_refinements"] = sum(
        1 for c, d in zip(cert_chain, cert_chain[1:])
        if (r := attempt(c, d)) and r.evidence == CERTIFIED and r.enclosure.contains(F(1, 5)) and not r.conditions)
    conditional = sum(1 for c, d in zip(chain, chain[1:])
                      if (r := attempt(c, d)) and r.evidence == DECLARED and len(r.conditions) == 2)
    handmade = Carrier("fabricated", X2, F(1, 2), ri.Interval(F(1, 2)), 2, 0)
    r = attempt(trapezoid_certified(X2, 1), handmade)
    conditional += bool(r and r.enclosure == ri.Interval(F(1, 2)) and r.evidence == DECLARED
                        and r.conditions == ("fabricated: declared constant C = 0 bounds the defect",))
    counts["declared_refinements_conditional"] = conditional
    # certified M2 = sum j (j - 1) |c_j|: equals the declared bound on x^2, x^3, x^4, and the
    # certified carriers enclose the exact integral for N = 1..64 on those and on x^3 - x^2
    counts["certified_m2_equals_declared"] = sum(1 for f, _, m2 in CASES.values() if f.m2_bound == m2)
    contained = 0
    for f in (X2, X3, X4, X3_MINUS_X2):
        contained += sum(1 for n in range(1, 65) if trapezoid_certified(f, n).enclosure.contains(f.exact_value))
    counts["certified_contained"] = contained
    mismatches = [{"count": k, "expected": expected.get(k), "got": v}
                  for k, v in sorted(counts.items()) if expected.get(k) != v]
    res = {"ok": not mismatches, "mismatches": mismatches, "label": LABEL, "bound": BOUND}
    res.update(counts)
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
