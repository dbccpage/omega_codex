#!/usr/bin/env python3
"""Finite computation: the relative holonomy of three parallel edges, the minimum repair
cost and the intensity as functions of it, and what the cost loses.

What is computed (exact integers throughout, no floating point).
 1. Gap formula. For every order N in 1..12 and every class (d1, d2) with
    0 <= d1, d2 < N: the minimum of the three-edge repair cost of the phases (0, d1, d2)
    by exhaustive search, against N minus the largest cyclic gap of the points 0, d1, d2.
    At order 6, for d1, d2 in -6..11: how often the formula exceeds the searched minimum
    (it must never), and how often it is strictly below it outside the residue range.
 2. The space at order 6. For all phase triples k in 0..11 (two periods, 1728 triples):
    the class relHol6(k) as the Lean module defines it; whether the searched minimum cost
    and the Eisenstein intensity are constant on each fibre; the number of classes; the
    table of (cost, intensity) over the 36 classes; whether the cost is a function of the
    intensity, and the intensity of the cost. For all pairs of residue triples (46656
    pairs): whether equal classes and "one common shift modulo 6 relates the triples"
    agree.
 3. Orders 1..24, exact arithmetic in Z[x] modulo the cyclotomic polynomial of the order:
    for each order, whether the minimum cost (gap formula) is a function of the intensity
    over the N^2 classes. The orders at which it is not are listed.
 4. Readouts of Gaussian-integer pairs on the box -3..3 (2401 pairs): the halves
    (mix - w1 - w2) / 2 and (w1 + w2 - quad) / 2 against Re and Im of conj(z1) z2; the
    norm identity; the coherence identity; the tuple (1, 1, 2, 3) against all 16 pairs of
    Gaussian units (these are all pairs with weights (1, 1)); the tuple (3, 3, 12, 6).
 5. Fixed lift: minima over the common value alone for the labels (6, 0, 2), (6, 1, 2).

Task, comparison class, cost measure of the repair cost. Task: on three parallel paths
with integer phase labels, minimise the sum of the distances |x_i - a| of the labels from
one common value, over the admitted common values and lifts. The labels all equal one
common value only when the phases agree modulo N; otherwise the minimum is positive.
Comparison class: all integer common values a, and all lifts x_i = k_i + N n_i of the
phase labels. Searched: n_i in -1..1 and a in -N..2N. Written argument that this covers
every integer lift and common value for labels 0 <= k_i < N (not a Lean statement): adding
N to a and 1 to every n_i changes no residual, so 0 <= a < N can be assumed; then
-N < k_i - a < N, so each |k_i + N n_i - a| is smallest at some n_i in -1..1. For labels
outside 0..N-1 the search is run on their residues. Cost measure: sum over edges of
|x_i - a| in units of one N-th of a turn.

Negative cases, each must be refused: equal minima of the two named triples under the
named fixed lift; the gap formula without the wrap-around gap; the gap formula as an
attained value outside the residue range; a decoder from the minimum cost to the intensity
at order 6; a decoder from the intensity to the class at order 6; a decoder from the first
difference alone to the intensity; the minimum cost as a function of the intensity at
order 24; equal minimum with lifts by half turns; a decoder from the three readouts to
Re z1; the coherence identity as a sufficient condition; a refusal of the tuple
(1, 1, 2, 4), which a pair produces.

Source: new code for the slice "relative holonomy bridge" of the study "Three action
principles, one witness?" (2026-11-11). Nothing is copied from a legacy repository.

Bound: orders 1..12 for the gap formula against search; labels -6..11 at order 6 for the
range control; triples in 0..11 at order 6; orders 1..24 for the cyclotomic comparison;
Gaussian box -3..3; lifts n_i in -1..1; common values a in -N..2N.

Cost of this check: "work units" = classes, triples, pairs and search steps performed (a
count of loop steps, reported in "cost"); it is not a bound for other sizes.

A pass shows: at the stated bounds, zero disagreements between the gap formula and the
search, constancy of cost and intensity on the 36 fibres at order 6, fibres equal to the
orbits of a common shift, the six rows of the table with the class counts below, the minimum cost as a function of the intensity at
every order below 24 and not at order 24, zero disagreements for the halved decoder and
the two identities, and the eleven refusals. A pass does not show: the gap formula at
orders above 12 (the Lean module states it for every order), the comparison of cost and
intensity above order 24, anything about amplitudes that are not Gaussian integers or
roots of unity of these orders, any statement about a continuum, or that the cost is a
physical action.

Lean module: WitnessedDifference.RelativeHolonomyBridge. Theorems whose statements these
counts instantiate at the finite bound: fixed_lift_minima_differ, gapCostN_lower,
gapCostN_attained, min_cost_is_gapCostN, relHol6_image, relHol6_eq_iff,
min_cost_is_hCost_of_relHol6, hCost_nonneg, intensity3_shift,
intensity_is_hIntensity_of_relHol6, intensity_does_not_factor_through_min_cost,
cost_intensity_table_order6, min_cost_factors_through_intensity_order6,
three_readouts_decode_relative_phase_exact, relative_data_norm, readout_coherence,
readout_tuple_refused. Differences: the Lean statements hold for every order, every
integer phase triple, every integer lift and every Gaussian-integer pair; here they are
counted at the bounds above. Item 3 is a Lean statement at order 6 and, for the named
pair (0, 0, 8), (0, 3, 9), at order 24 (min_cost_does_not_factor_through_intensity_order24);
the census over orders 1..24 is not.

AuthorityEffect: None; finite integer check. Arithmetic is int only.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
BOX = 3
MAX_SEARCH_ORDER = 12
MAX_CYCLOTOMIC_ORDER = 24
BOUND = ("orders 1..12, gap formula against search; labels -6..11 at order 6; triples "
         "0..11 at order 6; orders 1..24, cyclotomic; Gaussian box -3..3 (2401 pairs); "
         "lifts -1..1; common values -N..2N")

EXPECTED = {
    "gap_classes_searched": 650,
    "gap_formula_vs_search_disagreements": 0,
    "order6_wide_labels": 324,
    "order6_wide_formula_above_minimum": 0,
    "order6_wide_formula_below_minimum": 273,
    "order6_wide_formula_below_minimum_inside_range": 0,
    "order6_triples": 1728,
    "order6_classes": 36,
    "order6_fibres_cost_not_constant": 0,
    "order6_fibres_intensity_not_constant": 0,
    "order6_residue_triple_pairs": 46656,
    "order6_fibre_vs_orbit_disagreements": 0,
    "order6_table": [[0, 9, 1], [1, 7, 6], [2, 3, 6], [2, 4, 6], [3, 1, 15], [4, 0, 2]],
    "order6_cost_values_with_several_intensities": 1,
    "order6_intensity_values_with_several_costs": 0,
    "orders_cost_not_a_function_of_intensity": [24],
    "order24_named_pair": [[8, 9], 1],
    "box_pairs": 2401,
    "halved_decoder_disagreements": 0,
    "norm_identity_disagreements": 0,
    "coherence_identity_disagreements": 0,
    "unit_pairs_with_readouts_1_1_2_3": 0,
    "tuple_3_3_12_6": [1, 0],
    "fixed_lift_minima_first_phase_one_turn": [6, 5],
    "refused_claims": 11,
    "cost": 854397,
}


# ---------------------------------------------------------------- repair cost
def edge_cost(xs, a):
    return sum(abs(x - a) for x in xs)


def lifted_cost_search(ks, n, tally, lift=None):
    """Minimum of sum |k_i + lift*n_i - a| over n_i in -1..1 and a in -n..2n."""
    step = n if lift is None else lift
    best = None
    for shifts in itertools.product((-1, 0, 1), repeat=len(ks)):
        xs = [k + step * m for k, m in zip(ks, shifts)]
        for a in range(-n, 2 * n + 1):
            tally[0] += 1
            c = edge_cost(xs, a)
            if best is None or c < best:
                best = c
    return best


def fixed_lift_minimum(xs, tally):
    """Minimum of sum |x_i - a| over every integer a, for fixed labels xs. Outside the
    interval from min(xs) to max(xs) the sum only grows, so that interval is searched."""
    best = None
    for a in range(min(xs), max(xs) + 1):
        tally[0] += 1
        c = edge_cost(xs, a)
        if best is None or c < best:
            best = c
    return best


def largest_gap(n, d1, d2):
    """As the Lean definition largestGap, for any integers d1, d2."""
    lo, hi = min(d1, d2), max(d1, d2)
    return max(max(lo, hi - lo), n - hi)


def gap_cost(n, d1, d2):
    """As the Lean definition gapCostN: n minus the largest cyclic gap."""
    return n - largest_gap(n, d1, d2)


def gap_cost_without_wrap(n, d1, d2):
    """A wrong formula: the gap across the turn is left out."""
    lo, hi = min(d1, d2), max(d1, d2)
    return n - max(lo, hi - lo)


def rel_hol6(k):
    """As the Lean definition relHol6, in natural-number arithmetic."""
    return ((k[1] + 6 - k[0] % 6) % 6, (k[2] + 6 - k[0] % 6) % 6)


# ------------------------------------------------------ Eisenstein basis (1, omega)
SIXTH = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def intensity6(ks):
    a = sum(SIXTH[k % 6][0] for k in ks)
    b = sum(SIXTH[k % 6][1] for k in ks)
    return a * a - a * b + b * b


# ------------------------------------------- Z[x] modulo the cyclotomic polynomial
def poly_divide_exact(num, den):
    """Quotient of integer polynomials (coefficient lists, lowest degree first) by a monic
    divisor; raises if the remainder is not zero."""
    num = list(num)
    out = [0] * (len(num) - len(den) + 1)
    for i in range(len(out) - 1, -1, -1):
        q = num[i + len(den) - 1]
        out[i] = q
        for j, c in enumerate(den):
            num[i + j] -= q * c
    if any(num):
        raise AssertionError("division is not exact")
    return out


def cyclotomic(n, cache={}):
    """The n-th cyclotomic polynomial: x^n - 1 divided by the polynomials of the proper
    divisors of n."""
    if n not in cache:
        poly = [-1] + [0] * (n - 1) + [1]
        for d in range(1, n):
            if n % d == 0:
                poly = poly_divide_exact(poly, cyclotomic(d))
        cache[n] = poly
    return cache[n]


def reduce_mod(poly, phi):
    """Remainder of an integer polynomial modulo the monic polynomial phi."""
    poly = list(poly)
    deg = len(phi) - 1
    for i in range(len(poly) - 1, deg - 1, -1):
        q = poly[i]
        if q:
            for j, c in enumerate(phi):
                poly[i - deg + j] -= q * c
    return tuple(poly[:deg]) if len(poly) >= deg else tuple(poly + [0] * (deg - len(poly)))


def intensity_cyclotomic(ks, n):
    """|sum of zeta_n^k|^2 = sum over ordered pairs of zeta_n^(k_i - k_j), as an element
    of Z[x] modulo the n-th cyclotomic polynomial. Two such elements are equal exactly
    when their reduced coefficient tuples are equal."""
    poly = [0] * n
    for ki in ks:
        for kj in ks:
            poly[(ki - kj) % n] += 1
    return reduce_mod(poly, cyclotomic(n))


# ------------------------------------------------------------- Gaussian integers
def gnorm(z):
    return z[0] * z[0] + z[1] * z[1]


def gadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gconj(z):
    return (z[0], -z[1])


GI = (0, 1)
UNITS = ((1, 0), (0, 1), (-1, 0), (0, -1))


def weights(p):
    return (gnorm(p[0]), gnorm(p[1]))


def mix(p):
    return gnorm(gadd(p[0], p[1]))


def quad(p):
    return gnorm(gadd(p[0], gmul(GI, p[1])))


def rel(p):
    """(c, s) = (Re, Im) of conj(z1) z2."""
    return gmul(gconj(p[0]), p[1])


def readouts(p):
    return (weights(p), mix(p), quad(p))


def coherent(w1, w2, m, q):
    return (m - w1 - w2) ** 2 + (w1 + w2 - q) ** 2 == 4 * w1 * w2


def is_function(pairs):
    """pairs: iterable of (report, decision). True when each report has one decision."""
    seen = {}
    for r, d in pairs:
        if seen.setdefault(r, d) != d:
            return False
    return True


# ----------------------------------------------------------------- the censuses
def gap_census(tally):
    classes = bad = 0
    for n in range(1, MAX_SEARCH_ORDER + 1):
        for d1 in range(n):
            for d2 in range(n):
                classes += 1
                if lifted_cost_search((0, d1, d2), n, tally) != gap_cost(n, d1, d2):
                    bad += 1
    wide = above = below = below_inside = 0
    for d1 in range(-6, 12):
        for d2 in range(-6, 12):
            wide += 1
            true_min = lifted_cost_search((0, d1 % 6, d2 % 6), 6, tally)
            g = gap_cost(6, d1, d2)
            if g > true_min:
                above += 1
            if g < true_min:
                below += 1
                if 0 <= d1 < 6 and 0 <= d2 < 6:
                    below_inside += 1
    return {
        "gap_classes_searched": classes,
        "gap_formula_vs_search_disagreements": bad,
        "order6_wide_labels": wide,
        "order6_wide_formula_above_minimum": above,
        "order6_wide_formula_below_minimum": below,
        "order6_wide_formula_below_minimum_inside_range": below_inside,
    }


def order6_census(tally):
    by_class = {}
    cost_cache = {}
    triples = 0
    for k in itertools.product(range(12), repeat=3):
        triples += 1
        tally[0] += 1
        res = tuple(x % 6 for x in k)
        if res not in cost_cache:
            cost_cache[res] = lifted_cost_search(res, 6, tally)
        by_class.setdefault(rel_hol6(k), set()).add((cost_cache[res], intensity6(k)))
    residues = list(itertools.product(range(6), repeat=3))
    pair_count = orbit_bad = 0
    for k in residues:
        for kk in residues:
            pair_count += 1
            tally[0] += 1
            shifted = any(all((y - x - s) % 6 == 0 for x, y in zip(k, kk)) for s in range(6))
            if (rel_hol6(k) == rel_hol6(kk)) != shifted:
                orbit_bad += 1
    cost_bad = sum(1 for v in by_class.values() if len({c for c, _ in v}) > 1)
    int_bad = sum(1 for v in by_class.values() if len({i for _, i in v}) > 1)
    rows = {}
    for h, v in by_class.items():
        for pair in v:
            rows[pair] = rows.get(pair, 0) + 1
    table = [[c, i, cnt] for (c, i), cnt in sorted(rows.items())]
    by_cost, by_int = {}, {}
    for c, i in rows:
        by_cost.setdefault(c, set()).add(i)
        by_int.setdefault(i, set()).add(c)
    return by_class, {
        "order6_triples": triples,
        "order6_classes": len(by_class),
        "order6_fibres_cost_not_constant": cost_bad,
        "order6_fibres_intensity_not_constant": int_bad,
        "order6_residue_triple_pairs": pair_count,
        "order6_fibre_vs_orbit_disagreements": orbit_bad,
        "order6_table": table,
        "order6_cost_values_with_several_intensities":
            sum(1 for v in by_cost.values() if len(v) > 1),
        "order6_intensity_values_with_several_costs":
            sum(1 for v in by_int.values() if len(v) > 1),
    }


def cyclotomic_census(tally):
    failing = []
    for n in range(1, MAX_CYCLOTOMIC_ORDER + 1):
        pairs = []
        for d1 in range(n):
            for d2 in range(n):
                tally[0] += 1
                pairs.append((intensity_cyclotomic((0, d1, d2), n), gap_cost(n, d1, d2)))
        if not is_function(pairs):
            failing.append(n)
    same = int(intensity_cyclotomic((0, 0, 8), 24) == intensity_cyclotomic((0, 3, 9), 24))
    named = [[gap_cost(24, 0, 8), gap_cost(24, 3, 9)], same]
    return {"orders_cost_not_a_function_of_intensity": failing, "order24_named_pair": named}


def readout_census(tally):
    rng = range(-BOX, BOX + 1)
    pts = [((a, b), (c, d)) for a in rng for b in rng for c in rng for d in rng]
    tally[0] += len(pts)
    bad_half = bad_norm = bad_coh = 0
    for p in pts:
        (w1, w2), m, q = readouts(p)
        c, s = rel(p)
        if (m - w1 - w2) % 2 or (w1 + w2 - q) % 2 \
                or ((m - w1 - w2) // 2, (w1 + w2 - q) // 2) != (c, s):
            bad_half += 1
        if c * c + s * s != w1 * w2:
            bad_norm += 1
        if not coherent(w1, w2, m, q):
            bad_coh += 1
    unit_pairs = [(u, v) for u in UNITS for v in UNITS]
    tally[0] += len(unit_pairs)
    hits = sum(1 for p in unit_pairs if readouts(p) == ((1, 1), 2, 3))
    norm3 = sum(1 for a in range(-1, 2) for b in range(-1, 2) if a * a + b * b == 3)
    return pts, {
        "box_pairs": len(pts),
        "halved_decoder_disagreements": bad_half,
        "norm_identity_disagreements": bad_norm,
        "coherence_identity_disagreements": bad_coh,
        "unit_pairs_with_readouts_1_1_2_3": hits,
        "tuple_3_3_12_6": [int(coherent(3, 3, 12, 6)), norm3],
    }


def controls(pts, by_class, tally):
    out = {}
    refused = 0
    a_triple, b_triple = (0, 0, 2), (0, 1, 2)
    ca = lifted_cost_search(a_triple, 6, tally)
    cb = lifted_cost_search(b_triple, 6, tally)
    # valid controls: the values the Lean statements name
    out["control_ok"] = (
        ca == 2 and cb == 2 and gap_cost(6, 0, 2) == 2 and gap_cost(6, 1, 2) == 2
        and intensity6(a_triple) == 3 and intensity6(b_triple) == 4
        and rel_hol6(a_triple) == (0, 2) and rel_hol6(b_triple) == (1, 2)
        and readouts(((1, 0), (0, -1))) == ((1, 1), 2, 4)
        and is_function((readouts(p), rel(p)) for p in pts)
    )
    tally[0] += len(pts)
    # negative 1: equal minima under the fixed lift (first phase lifted by one turn)
    fa = fixed_lift_minimum([6, 0, 2], tally)
    fb = fixed_lift_minimum([6, 1, 2], tally)
    out["fixed_lift_minima_first_phase_one_turn"] = [fa, fb]
    if ca == cb and fa != fb:
        refused += 1
    # negative 2: the gap formula without the wrap-around gap, at the class (0, 0)
    if gap_cost_without_wrap(6, 0, 0) != lifted_cost_search((0, 0, 0), 6, tally):
        refused += 1
    # negative 3: the gap formula as an attained value outside the residue range
    if gap_cost(6, 3, 9) != lifted_cost_search((0, 3, 9 % 6), 6, tally):
        refused += 1
    classes = {h: next(iter(v)) for h, v in by_class.items()}
    # negative 4: a decoder from the minimum cost to the intensity, on the named classes
    if classes[(0, 2)][0] == classes[(1, 2)][0] and classes[(0, 2)][1] != classes[(1, 2)][1] \
            and not is_function(classes.values()):
        refused += 1
    # negative 5: a decoder from the intensity to the class
    if not is_function((i, h) for h, (_, i) in classes.items()):
        refused += 1
    # negative 6: a decoder from the first difference alone to the intensity
    if not is_function((h[0], i) for h, (_, i) in classes.items()):
        refused += 1
    # negative 7: the minimum cost as a function of the intensity at order 24
    if intensity_cyclotomic((0, 0, 8), 24) == intensity_cyclotomic((0, 3, 9), 24) \
            and gap_cost(24, 0, 8) != gap_cost(24, 3, 9) \
            and lifted_cost_search((0, 0, 8), 24, tally) == gap_cost(24, 0, 8) \
            and lifted_cost_search((0, 3, 9), 24, tally) == gap_cost(24, 3, 9):
        refused += 1
    # negative 8: the same minimum with lifts by half turns
    if lifted_cost_search(a_triple, 6, tally, lift=3) != ca:
        refused += 1
    # negative 9: a decoder from the three readouts to Re z1, on (1, 1) and (i, i)
    p, q = ((1, 0), (1, 0)), ((0, 1), (0, 1))
    if readouts(p) == readouts(q) and p[0][0] != q[0][0] \
            and not is_function((readouts(t), t[0][0]) for t in pts):
        refused += 1
    tally[0] += len(pts)
    # negative 10: the coherence identity as a sufficient condition, on (3, 3, 12, 6)
    if coherent(3, 3, 12, 6) and not any(a * a + b * b == 3
                                         for a in range(-1, 2) for b in range(-1, 2)):
        refused += 1
    # negative 11: a refusal of the tuple (1, 1, 2, 4), which the pair (1, -i) produces
    if coherent(1, 1, 2, 4) and readouts(((1, 0), (0, -1))) == ((1, 1), 2, 4):
        refused += 1
    out["refused_claims"] = refused
    out["negatives_refused"] = refused == 11
    return out


def run_checks(expected=EXPECTED):
    tally = [0]
    counts = gap_census(tally)
    by_class, c6 = order6_census(tally)
    counts.update(c6)
    counts.update(cyclotomic_census(tally))
    pts, cr = readout_census(tally)
    counts.update(cr)
    ctl = controls(pts, by_class, tally)
    for key in ("fixed_lift_minima_first_phase_one_turn", "refused_claims"):
        counts[key] = ctl[key]
    counts["cost"] = tally[0]
    mismatches = [
        {"count": k, "expected": expected.get(k), "got": v}
        for k, v in sorted(counts.items()) if expected.get(k) != v
    ]
    ok = not mismatches and ctl["control_ok"] and ctl["negatives_refused"]
    if not ctl["control_ok"]:
        mismatches.append({"count": "control", "expected": True, "got": False})
    if not ctl["negatives_refused"]:
        mismatches.append({"count": "negatives_refused", "expected": True, "got": False})
    res = {"ok": ok, "mismatches": mismatches, "label": LABEL, "bound": BOUND,
           "control_ok": ctl["control_ok"], "negatives_refused": ctl["negatives_refused"]}
    res.update(counts)
    return res


def main(argv=None):
    res = run_checks()
    print(json.dumps(res, sort_keys=True))
    print("PASS" if res["ok"] else "FAIL")
    return 0 if res["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
