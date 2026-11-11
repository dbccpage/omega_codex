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
 3. Status. neville_at_zero returns an Extraction, never a bare number: the apex (a Fraction
    or an Interval) together with the status UNCERTIFIED_EXTRACTION_PROXY, the assumptions
    under which it would be the limit, and its provenance (method, script, p, lengths and
    values). The provenance has a fixed schema and is checked at construction: an Extraction
    whose method or script is not this one's, or whose value is not the tableau apex of its
    recorded p, lengths and values, is refused. The apex is the value at x = 0 of the interpolating polynomial, not a certified
    thermodynamic limit, and a caller that wants the number must read .value, past the label.
    An Extraction is immutable, does no arithmetic and equals only an Extraction. The check
    output carries the same status, and the check counts that every extraction it makes
    (40 exact, 8 interval) carries it.

Negative cases:
 - data with the wrong power (g = f + c L^-3 extrapolated with p = 2) do not return f;
 - n nodes do not return f for a polynomial of degree n in x;
 - one node, a repeated chain length, or a non-positive length raise ValueError;
 - the input contract is exact: p must be an int >= 1 (p = 0, p = -1 raise ValueError;
   p = 1/2, a float or a bool raise TypeError, since 6 ** 0.5 is a float whose binary value
   a Fraction would keep), lengths must be ints, values must be ints, Fractions or
   Intervals (floats and bools raise TypeError), and len(values) must equal len(lengths)
   (a surplus or missing value raises ValueError instead of being ignored);
 - an Extraction with assumptions other than ASSUMPTIONS, an empty provenance, another method or script, or values it was not
   computed from raises ValueError.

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


SCRIPT = "scripts/check_ftc_neville_extrapolation.py"
ASSUMPTIONS = (
    "the data are a polynomial of degree < n in x = L^-p, n the number of lengths; not checked "
    "here (declared regularity, OWED G4)",
    "no bound on the remainder of data that are not such a polynomial is given or used",
    "the value is the interpolating polynomial at x = 0, not a certified limit",
)


class Extraction:
    """An extrapolated value that keeps its epistemic status across function boundaries.

    Immutable; equal only to an Extraction with the same fields; no arithmetic.
    """

    __slots__ = ("value", "status", "assumptions", "provenance")

    def __init__(self, value, status, assumptions, provenance):
        if status != STATUS:
            raise ValueError(f"an extraction here is {STATUS}, not {status!r}")
        if isinstance(value, bool) or not isinstance(value, (F, int, ri.Interval)):
            raise TypeError("value must be a Fraction or an Interval")
        assumptions = tuple(assumptions)
        if not assumptions or not all(isinstance(a, str) and a for a in assumptions):
            raise ValueError("an extraction must state its assumptions")
        if assumptions != ASSUMPTIONS:
            raise ValueError("an extraction carries exactly the canonical ASSUMPTIONS of this method")
        value = F(value) if isinstance(value, int) else value
        provenance = checked_provenance(value, provenance)
        for k, v in (("value", value), ("status", status),
                     ("assumptions", assumptions), ("provenance", provenance)):
            object.__setattr__(self, k, v)

    def __setattr__(self, name, value):
        raise AttributeError("Extraction is immutable")

    def _key(self):
        return (self.value, self.status, self.assumptions, self.provenance)

    def __eq__(self, other):
        return isinstance(other, Extraction) and self._key() == other._key()

    __hash__ = None

    def __repr__(self):
        return f"Extraction({self.value!r}, {self.status})"


METHOD = "neville_tableau_at_x0"
PROVENANCE_KEYS = ("method", "script", "p", "lengths", "values")


def checked_provenance(value, provenance):
    """The complete provenance schema, checked against a recomputation from its own inputs.

    Provenance is (method, script, p, lengths, values) in that order, with this module's method
    and script; the value must be what the tableau gives on those inputs. Returns the canonical
    tuple; raises ValueError for an empty, partial, reordered, relabelled or unbound record.
    """
    try:
        provenance = tuple(provenance)
        keys = tuple(k for k, _ in provenance)
    except (TypeError, ValueError):
        raise ValueError("provenance must be a sequence of (key, value) pairs") from None
    if keys != PROVENANCE_KEYS:
        raise ValueError(f"provenance must have exactly the keys {PROVENANCE_KEYS}, got {keys}")
    prov = dict(provenance)
    if prov["method"] != METHOD:
        raise ValueError(f"provenance method {prov['method']!r} is not {METHOD!r}")
    if prov["script"] != SCRIPT:
        raise ValueError(f"provenance script {prov['script']!r} is not {SCRIPT!r}")
    try:
        recomputed, canonical = _neville_value(list(prov["lengths"]), list(prov["values"]), prov["p"])
    except (TypeError, ValueError) as exc:
        raise ValueError(f"provenance inputs are not a valid Neville input: {exc}") from None
    if canonical != tuple(provenance[2:]):
        raise ValueError("provenance inputs are not in canonical form")
    if recomputed != value:
        raise ValueError("the value is not the Neville apex of the recorded inputs")
    return provenance


def neville_at_zero(lengths, values, p):
    """Extrapolate to x = 0; returns an Extraction labelled UNCERTIFIED_EXTRACTION_PROXY."""
    value, prov = _neville_value(lengths, values, p)
    return Extraction(value, STATUS, ASSUMPTIONS, (("method", METHOD), ("script", SCRIPT)) + prov)


def _neville_value(lengths, values, p):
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
    return col[0], (("p", p), ("lengths", tuple(lengths)), ("values", tuple(values)))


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
            "labelled_extractions": 48, "refused_claims": 20}


def labelled(e, lengths, values, p):
    """The extraction carries its status, its assumptions and the exact provenance of this call."""
    if not (isinstance(e, Extraction) and e.status == STATUS and e.assumptions == ASSUMPTIONS):
        return False
    expected = ((("method", METHOD), ("script", SCRIPT), ("p", p), ("lengths", tuple(lengths)),
                 ("values", tuple(v if isinstance(v, ri.Interval) else ri.exact(v, "value") for v in values))))
    if e.provenance != expected:
        return False
    try:
        checked_provenance(e.value, e.provenance)
    except ValueError:
        return False
    return True


def run_checks(expected=EXPECTED):
    cs = cases()
    exact_ok = tagged = 0
    for n, p, c, ls in cs:
        vals = [poly(c, l, p) for l in ls]
        e = neville_at_zero(ls, vals, p)
        tagged += labelled(e, ls, vals, p)
        exact_ok += e.value == c[0]
    sound = corners = 0
    for n, p, c, ls in cs[::5]:
        radius = F(1, 1000)
        data = [ri.Interval(poly(c, l, p) - radius, poly(c, l, p) + radius) for l in ls]
        e = neville_at_zero(ls, data, p)
        tagged += labelled(e, ls, data, p)
        apex = e.value
        ok = True
        for pick in itertools.product((0, 1), repeat=len(ls)):
            pts = [d.lo if b == 0 else d.hi for d, b in zip(data, pick)]
            corners += 1
            ok &= apex.contains(neville_at_zero(ls, pts, p).value)
        sound += ok
    refused = 0
    ls = [4, 6, 8]
    if neville_at_zero(ls, [F(5, 7) + F(3, l ** 3) for l in ls], 2).value != F(5, 7):
        refused += 1
    c = [F(5, 7), F(1), F(1), F(1)]
    if neville_at_zero(ls, [poly(c, l, 2) for l in ls], 2).value != F(5, 7):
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
    # the label cannot be dropped or replaced: an extraction claiming another status, or none
    # of its assumptions, is refused at construction
    for bad in ((F(1), "CERTIFIED_LIMIT", ASSUMPTIONS, ()), (F(1), STATUS, (), ())):
        try:
            Extraction(*bad)
        except ValueError:
            refused += 1
    # review of #48 (5752992), finding 4: the assumptions are fixed, not the caller's prose
    try:
        Extraction(F(1), STATUS, ("This is a certified continuum limit",), ())
    except ValueError:
        refused += 1
    # review of #43 (1fd6994), finding 4: provenance is not free text. An empty record, another
    # method, another script, or values the apex was not computed from are each refused
    good = neville_at_zero([4, 8], [F(2) + F(5, 16), F(2) + F(5, 64)], 2)
    for k, v in (("method", "not_neville"), ("script", "fabricated.py"), ("values", (F(999), F(999)))):
        forged = tuple((key, v if key == k else old) for key, old in good.provenance)
        try:
            Extraction(good.value, STATUS, ASSUMPTIONS, forged)
        except ValueError:
            refused += 1
    try:
        Extraction(good.value, STATUS, ASSUMPTIONS, ())
    except ValueError:
        refused += 1
    counts = {"exact_recoveries": exact_ok, "interval_cases_sound": sound,
              "corner_checks": corners, "labelled_extractions": tagged, "refused_claims": refused}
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
