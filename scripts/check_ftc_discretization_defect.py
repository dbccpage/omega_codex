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
    a proof that the two carriers concern the same quantity.
 2. Trapezoid rule on [0, 1], C = M2 / 12 with M2 a declared bound on |f''|.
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
   [1, 3] pair above), and an empty or non-string observable raises.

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
BOUND = "trapezoid N = 1..64 on x^2, x^3, x^4; refinement chain N = 1, 2, 4, ..., 64"


class Carrier:
    def __init__(self, ident, observable, spacing, value, order, constant):
        if not isinstance(observable, str) or not observable:
            raise ValueError("observable must be a non-empty name")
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
        self.ident, self.observable, self.spacing, self.value = ident, observable, spacing, value
        self.order, self.constant = order, constant

    @property
    def defect_bound(self):
        return self.constant * self.spacing ** self.order

    @property
    def enclosure(self):
        b = self.defect_bound
        return ri.Interval(self.value.lo - b, self.value.hi + b)


def refine(coarse, fine):
    if coarse.observable != fine.observable:
        raise ValueError("carriers declare different observables: no common referent")
    if coarse.spacing <= fine.spacing:
        raise ValueError("coarse spacing must exceed fine spacing")
    if coarse.order != fine.order:
        raise ValueError("orders differ")
    if not coarse.enclosure.intersects(fine.enclosure):
        raise ValueError("enclosures are disjoint: the declared constant is too small")
    return coarse.enclosure.intersect(fine.enclosure)


def trapezoid(f, n, m2, observable="integral_0_1_x2"):
    h = F(1, n)
    t = h * ((f(F(0)) + f(F(1))) / 2 + sum(f(F(i, n)) for i in range(1, n)))
    return Carrier(f"trapezoid_N{n}", observable, h, ri.Interval(t), 2, F(m2) / 12)


CASES = {
    "x2": (lambda x: x * x, F(1, 3), 2),
    "x3": (lambda x: x ** 3, F(1, 4), 6),
    "x4": (lambda x: x ** 4, F(1, 5), 12),
}

EXPECTED = {
    "x2_contained": 64, "x3_contained": 64, "x4_contained": 64,
    "x2_tight": 64, "x3_error_is_h2_over_4": 64,
    "refinement_steps": 6, "refinement_keeps_value": 6, "defect_ratio_4": 6,
    "understated_misses": 64,
    "refused_claims": 10,
}


def run_checks(expected=EXPECTED):
    counts = {}
    for name, (f, exact_value, m2) in CASES.items():
        carriers = [trapezoid(f, n, m2, "integral_0_1_" + name) for n in range(1, 65)]
        counts[f"{name}_contained"] = sum(1 for c in carriers if c.enclosure.contains(exact_value))
        if name == "x2":
            counts["x2_tight"] = sum(1 for c in carriers
                                     if c.value.lo - exact_value == c.spacing ** 2 / 6
                                     and c.enclosure.lo == exact_value)
        if name == "x3":
            counts["x3_error_is_h2_over_4"] = sum(1 for c in carriers
                                                  if c.value.lo - exact_value == c.spacing ** 2 / 4)
    chain = [trapezoid(CASES["x2"][0], 2 ** k, 2) for k in range(7)]
    steps = keeps = ratio = 0
    for c, d in zip(chain, chain[1:]):
        try:
            r = refine(c, d)
        except ValueError:
            continue
        steps += 1
        # the fine enclosure lies inside the coarse one here, so the refined interval must be
        # exactly the fine enclosure, with lower end 1/3 (a hull or a superset fails this)
        keeps += r == d.enclosure and r.lo == F(1, 3)
        ratio += c.defect_bound == 4 * d.defect_bound
    counts.update(refinement_steps=steps, refinement_keeps_value=keeps, defect_ratio_4=ratio)
    under = [trapezoid(CASES["x2"][0], n, 1) for n in range(1, 65)]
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
        refine(chain[1], trapezoid(CASES["x3"][0], 4, 6, "integral_0_1_x3"))
    except ValueError:
        refused += 1
    counts["refused_claims"] = refused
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
