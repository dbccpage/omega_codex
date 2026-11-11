#!/usr/bin/env python3
"""Certified rational interval calculus: soundness checks by independent exact facts.

What is computed (exact rationals throughout, no floating point).
 1. pi. The Machin enclosure for 2..12 series terms lies inside the Archimedes bracket
    223/71 < pi < 22/7 (an independent polygon bound; the one-term enclosure is wider than
    the bracket and is left out), meets the reference bracket of width 10^-30 given by the
    published decimal digits of pi (an independent value, so a shifted or wrong pi fails),
    and all eleven enclosures meet pairwise; the 10-term width is below 10^-14.
 2. Round trips. For 17 rationals x in [-4, 4]: ln(exp([x])) contains x. For 15 positive
    rationals y: exp(ln([y])) contains y and sqrt([y])^2 contains y. For 9 values u in
    (-1, 1): exp(ln1p([u])) contains 1 + u, and the alternating and atanh routes to
    ln(1 + u) meet. On the interval [-1/2, 1/2], which straddles 0, the ln1p enclosure has
    its lower end below ln(1/2) (the legacy code returned a lower end above it). Each is a containment of an exact rational, so a pass is a check of
    soundness, not of agreement with floating point.
 3. Host amplitudes of stage 5 of the legacy Pontryagin programmes: a = sinc(pi/6) = 3/pi
    and its two-dimensional square 9/pi^2, with the unitarity deficits 1 - a^2 and
    1 - (9/pi^2)^2. The enclosures of 3/pi and 9/pi^2 are checked against the reference
    digits of pi. These are HOST_VALUE enclosures: certified intervals for numbers of the
    continuum host, not outputs of a finite cochain.

Negative cases, each must be refused:
 - ln1p_alternating with order 1 raises (legacy defect 1 returned [0, 0] for ln(3/2));
 - an exponential with its remainder dropped fails the round trip on some x > 0;
 - a pi enclosure shifted by 10^-6 leaves the Archimedes bracket or misses another
   member of the family;
 - float and bool scalars raise TypeError.

Source: atlas/finite_to_continuum/code/interval_calculus.py and stage 5 of
code/pontryagin_duality.py and code/coda_2d_pontryagin.py; the library is
scripts/ftc_rational_intervals.py (port with the two logarithm defects fixed).

Bound: the listed sample points and series orders only.

A pass shows: the enclosures at these points and orders contain the exact values named.
A pass does not show: soundness at other points or orders (each function's written
certificate covers that), any physical meaning of 3/pi, or that pi is an output of a
finite cochain (it is not; stage 4 of the legacy programme calls it a normalization).
"""
from __future__ import annotations

import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ftc_rational_intervals as ri  # noqa: E402

LABEL = "FINITE_COMPUTATION"
BOUND = "points listed in the module docstring; series orders 20 (exp), 25 (ln), 30 (ln1p)"

XS = [F(k, 2) for k in range(-8, 9)]
YS = [F(1, 7), F(1, 3), F(1, 2), F(2, 3), F(9, 10), F(1), F(11, 10), F(3, 2), F(2),
      F(5, 2), F(3), F(7), F(10), F(100), F(1, 1000)]
US = [F(-9, 10), F(-1, 2), F(-1, 3), F(-1, 10), F(1, 10), F(1, 3), F(1, 2), F(2, 3), F(9, 10)]

# Independent reference: the first 31 significant digits of pi (published decimal expansion),
# as a rational bracket of width 10^-30. Not computed by this repository.
PI_REF = ri.Interval(F("3.141592653589793238462643383279"), F("3.141592653589793238462643383280"))

EXPECTED = {
    "pi_enclosures_in_archimedes_bracket": 11,
    "pi_enclosures_meet_reference_digits": 11,
    "pi_pairs_meeting": 55,
    "pi_width_10_below_1e-14": True,
    "exp_ln_round_trips": 17,
    "ln_exp_round_trips": 15,
    "sqrt_round_trips": 15,
    "ln1p_round_trips": 9,
    "ln1p_routes_meeting": 9,
    "ln1p_straddling_interval_contains_ln_half": True,
    "host_amplitude_a_meets_3_over_reference_pi": True,
    "host_amplitude_a2d_meets_9_over_reference_pi_squared": True,
    "refused_claims": 4,
}


def round_trip_exp_ln(exp_fn, ln_fn, xs):
    return sum(1 for x in xs if ln_fn(exp_fn(ri.Interval(x))).contains(x))


def pi_census():
    fam = [ri.pi_interval(t) for t in range(2, 13)]
    arch = ri.Interval(F(223, 71), F(22, 7))
    inside = sum(1 for p in fam if arch.contains_interval(p))
    meet = sum(1 for i in range(11) for j in range(i + 1, 11) if fam[i].intersects(fam[j]))
    ref = sum(1 for p in fam if p.intersects(PI_REF))
    return fam, inside, meet, ref, ri.pi_interval(10).width < F(1, 10 ** 14)


def host_amplitudes():
    pi = ri.pi_interval(10)
    a = ri.Interval(3) / pi
    a2d = ri.Interval(9) / (pi * pi)
    out = {
        "a": a, "deficit": 1 - a * a,
        "a2d": a2d, "deficit2d": 1 - a2d * a2d,
    }
    # checked against the independent reference digits, not against the enclosure of pi used
    out["a_ref"] = a.intersects(ri.Interval(3) / PI_REF)
    out["a2d_ref"] = a2d.intersects(ri.Interval(9) / (PI_REF * PI_REF))
    return out


def negatives(fam):
    refused = 0
    try:
        ri.ln1p_alternating(F(1, 2), order=1)
    except ValueError:
        refused += 1

    def exp_no_remainder(x, order=20):
        def point(v):
            if v == 0:
                return F(1)
            if v < 0:
                return 1 / point(-v)
            term, total = F(1), F(1)
            for k in range(1, order + 1):
                term = term * v / k
                total += term
            return total
        return ri.Interval(point(x.lo), point(x.hi))

    if round_trip_exp_ln(exp_no_remainder, ri.ln_interval, XS) < len(XS):
        refused += 1
    shifted = [ri.Interval(p.lo + F(1, 10 ** 6), p.hi + F(1, 10 ** 6)) for p in fam]
    arch = ri.Interval(F(223, 71), F(22, 7))
    if not all(arch.contains_interval(p) for p in shifted) or \
            not all(shifted[i].intersects(fam[j]) for i in range(11) for j in range(11)):
        refused += 1
    bad = 0
    for v in (0.5, True):
        try:
            ri.Interval(v)
        except TypeError:
            bad += 1
    if bad == 2:
        refused += 1
    return refused


def run_checks(expected=EXPECTED):
    fam, inside, meet, ref, narrow = pi_census()
    counts = {
        "pi_enclosures_in_archimedes_bracket": inside,
        "pi_pairs_meeting": meet,
        "pi_enclosures_meet_reference_digits": ref,
        "pi_width_10_below_1e-14": narrow,
        "exp_ln_round_trips": round_trip_exp_ln(ri.exp_interval, ri.ln_interval, XS),
        "ln_exp_round_trips": sum(1 for y in YS
                                  if ri.exp_interval(ri.ln_interval(ri.Interval(y))).contains(y)),
        "sqrt_round_trips": sum(1 for y in YS if (ri.sqrt_interval(ri.Interval(y)) ** 2).contains(y)),
        "ln1p_round_trips": sum(1 for u in US
                                if ri.exp_interval(ri.ln1p_interval(ri.Interval(u))).contains(1 + u)),
        "ln1p_routes_meeting": sum(1 for u in US
                                   if ri.ln1p_interval(ri.Interval(u)).intersects(
                                       ri.ln_interval(ri.Interval(1 + u)))),
    }
    # legacy defect 2 on an interval: the lower end must lie below ln(1/2); certified by an
    # upper bound of exp at that end not exceeding 1/2 (order 40 keeps the exp width far below
    # the gap)
    lo = ri.ln1p_interval(ri.Interval(F(-1, 2), F(1, 2))).lo
    counts["ln1p_straddling_interval_contains_ln_half"] = ri.exp_point(lo, 40)[1] <= F(1, 2)
    host = host_amplitudes()
    counts["host_amplitude_a_meets_3_over_reference_pi"] = host["a_ref"]
    counts["host_amplitude_a2d_meets_9_over_reference_pi_squared"] = host["a2d_ref"]
    counts["refused_claims"] = negatives(fam)
    mismatches = [{"count": k, "expected": expected.get(k), "got": v}
                  for k, v in sorted(counts.items()) if expected.get(k) != v]
    res = {"ok": not mismatches, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
           "host_values": {k: [str(v.lo), str(v.hi)] for k, v in host.items() if not k.endswith("_ref")},
           "host_status": "HOST_VALUE"}
    res.update(counts)
    return res


def main(argv=None):
    res = run_checks()
    shown = {k: v for k, v in res.items() if k != "host_values"}
    print(json.dumps(shown, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
