#!/usr/bin/env python3
"""Neville extrapolation in x = L^(-p) to x = 0, over exact rationals and intervals.

What is computed.
 1. Exactness. For data g(L) = f + c1 L^(-p) + ... + c_{n-1} L^(-(n-1)p), a polynomial of
    degree < n in x = L^(-p), Neville's tableau at x = 0 returns f exactly. Checked on 40
    polynomials (n = 2..5 nodes, p = 1 and 2, rational coefficients from a fixed list) with
    chain lengths drawn from {4, 6, 8, 12, 16}.
 2. Interval cases. With interval data, the apex interval contains the point extrapolant
    of every corner choice of the data (all 2^n corners; since the extrapolant is affine in
    the data, the corners bound every choice inside the boxes) for 8 cases, one for each
    n = 2..5 and p = 1, 2. Soundness for other data rests on the inclusion property of the
    interval operations, not on this check.
 3. Status. The check output is labelled UNCERTIFIED_EXTRACTION_PROXY: the apex is the value
    at x = 0 of the interpolating polynomial, not a certified thermodynamic limit.

Negative cases:
 - data with the wrong power (g = f + c L^-3 extrapolated with p = 2) do not return f;
 - n nodes do not return f for a polynomial of degree n in x;
 - one node, a repeated chain length, or a non-positive length raise ValueError;
 - the input contract is exact: p must be an int >= 1 (p = 0, p = -1 raise ValueError;
   p = 1/2, a float or a bool raise TypeError, since 6 ** 0.5 is a float whose binary value
   a Fraction would keep), lengths must be ints, values must be ints, Fractions or
   Intervals (floats and bools raise TypeError), and len(values) must equal len(lengths)
   (a surplus or missing value raises ValueError instead of being ignored).

Source: atlas/finite_to_continuum/code/wilsonian_extrapolator.py. Not carried: extensive
data (is_density=False, g = Z(L)/L, the form Z(L) = L f + Delta(L)), the finite-size
residuals Delta(L), select_lengths and its KeyError on a missing length; the Meron numbers of
meron_wilsonian_bridge.py (Z(4) = 912, Z(6) = 33012, Z(8) = 973824), whose model module is not
in the source folder.

Bound: the polynomials and cases listed.

A pass shows: Neville elimination is exact on the polynomial data and encloses the corner
extrapolants on the interval cases listed.
A pass does not show: that any physical observable has a polynomial finite-size expansion,
or the size of the remainder for data that are not polynomial.
"""
from __future__ import annotations

import itertools
import json
import sys
from fractions import Fraction as F
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
import ftc_rational_intervals as ri  # noqa: E402

LABEL = "FINITE_COMPUTATION"
BOUND = "40 polynomial cases, 8 interval cases, lengths from {4, 6, 8, 12, 16}"
STATUS = "UNCERTIFIED_EXTRACTION_PROXY"
LENGTHS = (4, 6, 8, 12, 16)
COEFFS = (F(5, 7), F(-3), F(11, 2), F(1, 9), F(-13, 4), F(2), F(7, 3))


def neville_at_zero(lengths, values, p):
    """T_{i,k} = (L_{i+k}^p T_{i+1,k-1} - L_i^p T_{i,k-1}) / (L_{i+k}^p - L_i^p)."""
    if isinstance(p, bool) or not isinstance(p, int):
        raise TypeError(f"p must be an int, got {type(p).__name__}")
    if p < 1:
        raise ValueError("p must be >= 1")
    if len(values) != len(lengths):
        raise ValueError("one value per chain length is required")
    if any(isinstance(v, str) for v in values):
        raise TypeError("values must be numbers or Intervals")
    values = [v if isinstance(v, ri.Interval) else ri.exact(v, "value") for v in values]
    if len(lengths) < 2:
        raise ValueError("at least two chain lengths are required")
    if len(set(lengths)) != len(lengths):
        raise ValueError("chain lengths must be distinct")
    if any(ri.exact_int(l, "length") <= 0 for l in lengths):
        raise ValueError("chain lengths must be positive")
    order = sorted(range(len(lengths)), key=lambda i: lengths[i])
    ls = [lengths[i] for i in order]
    col = [values[i] for i in order]
    for k in range(1, len(ls)):
        col = [(col[i + 1] * F(ls[i + k] ** p) - col[i] * F(ls[i] ** p)) /
               F(ls[i + k] ** p - ls[i] ** p) for i in range(len(ls) - k)]
    return col[0]


def poly(coeffs, l, p):
    x = F(1, l ** p)
    return sum(c * x ** j for j, c in enumerate(coeffs))


def cases():
    out = []
    for n in range(2, 6):
        for p in (1, 2):
            for shift in range(5):
                coeffs = [COEFFS[(shift + j) % len(COEFFS)] for j in range(n)]
                ls = [LENGTHS[(shift + j) % len(LENGTHS)] for j in range(n)]
                out.append((n, p, coeffs, ls))
    return out


EXPECTED = {"exact_recoveries": 40, "interval_cases_sound": 8, "corner_checks": 120,
            "refused_claims": 13}


def run_checks(expected=EXPECTED):
    cs = cases()
    exact_ok = sum(1 for n, p, c, ls in cs
                   if neville_at_zero(ls, [poly(c, l, p) for l in ls], p) == c[0])
    sound = corners = 0
    for n, p, c, ls in cs[::5]:
        radius = F(1, 1000)
        data = [ri.Interval(poly(c, l, p) - radius, poly(c, l, p) + radius) for l in ls]
        apex = neville_at_zero(ls, data, p)
        ok = True
        for pick in itertools.product((0, 1), repeat=len(ls)):
            pts = [d.lo if b == 0 else d.hi for d, b in zip(data, pick)]
            corners += 1
            ok &= apex.contains(neville_at_zero(ls, pts, p))
        sound += ok
    refused = 0
    ls = [4, 6, 8]
    if neville_at_zero(ls, [F(5, 7) + F(3, l ** 3) for l in ls], 2) != F(5, 7):
        refused += 1
    c = [F(5, 7), F(1), F(1), F(1)]
    if neville_at_zero(ls, [poly(c, l, 2) for l in ls], 2) != F(5, 7):
        refused += 1
    for bad in (([4], [F(1)]), ([4, 4], [F(1), F(1)]), ([0, 4], [F(1), F(1)])):
        try:
            neville_at_zero(bad[0], bad[1], 2)
        except ValueError:
            refused += 1
    for bad_p in (0, -1):
        try:
            neville_at_zero([4, 6], [F(1), F(1)], bad_p)
        except ValueError:
            refused += 1
    for bad_p in (F(1, 2), 0.5, True):
        try:
            neville_at_zero([4, 6], [F(1), F(1)], bad_p)
        except TypeError:
            refused += 1
    for bad in (([4, 6], [F(1), F(1), F(1)]), ([4, 6, 8], [F(1), F(1)])):
        try:
            neville_at_zero(bad[0], bad[1], 2)
        except ValueError:
            refused += 1
    try:
        neville_at_zero([4, 6], [F(1), 0.5], 2)
    except TypeError:
        refused += 1
    counts = {"exact_recoveries": exact_ok, "interval_cases_sound": sound,
              "corner_checks": corners, "refused_claims": refused}
    mismatches = [{"count": k, "expected": expected.get(k), "got": v}
                  for k, v in sorted(counts.items()) if expected.get(k) != v]
    res = {"ok": not mismatches, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
           "extraction_status": STATUS}
    res.update(counts)
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
