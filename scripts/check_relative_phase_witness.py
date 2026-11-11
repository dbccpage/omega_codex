#!/usr/bin/env python3
"""Finite computation: what three readouts and one L1 repair cost carry about relative
phase, on Gaussian-integer amplitude pairs and on roots of unity of order 6 and 12.

What is computed (exact integers throughout, no floating point).
 1. Gaussian box. All pairs (z1, z2) of Gaussian integers with real and imaginary parts
    in -3..3 (7^4 = 2401 pairs). Readouts, each computed from its definition as a squared
    modulus: weights = (|z1|^2, |z2|^2), mix = |z1 + z2|^2, quad = |z1 + i z2|^2. Relative
    data: c = Re(conj(z1) z2), s = Im(conj(z1) z2).
    - the two laws mix = w1 + w2 + 2c and quad = w1 + w2 - 2s, pair by pair;
    - fibres of the report maps weights, (weights, mix), (weights, mix, quad): on how many
      fibres the next readout, the pair (2c, 2s), and the coordinate Re z1 take more than
      one value.
 2. Two paths, twelfth roots of unity. Amplitudes (1, zeta^k), k = 0..11, in Z[zeta_12]
    (basis 1, x, x^2, x^3 with x^4 = x^2 - 1). Number of distinct values over the twelve
    relative phases of: the branch densities, the intensity, the quadrature intensity,
    the lifted two-edge repair cost, the pair (intensity, quadrature), the pair (cost,
    orientation bit).
 3. Three paths, roots of unity of order N in {6, 12}. Relative phases (0, j, k), N^2
    pairs. Lifted three-edge repair cost by exhaustive search, against the closed form
    N minus the largest cyclic gap; distinct cost values, distinct intensities, and how
    many intensities share one cost value. For N = 6 the intensity is recomputed in the
    Eisenstein basis (1, omega) used by the Lean module and the two paths are compared.
 4. Two controls on how the Lean statements may be read. Fixed lift: for the triples
    (0, 0, 2) and (0, 1, 2) with the first phase lifted by one turn, the labels are
    (6, 0, 2) and (6, 1, 2) and the minima over the common value a alone are 6 and 5, so
    the equal minimum 2 of the two triples is an equality of minima over all lifts and
    common values together, not lift by lift. Readout fibre: the pairs (5, 5) and
    (3 + 4i, 3 + 4i) have the same three readouts and are not related by one of the four
    Gaussian units, so the three readouts do not fix the pair up to those units.

Task, comparison class, cost measure of the repair cost. Task: on a bundle of parallel
paths with integer phase labels, minimise the sum of the distances |x_i - a| of the labels
from one common value, over the admitted common values and lifts. The labels all equal
one common value only when the phases agree modulo N; otherwise the minimum is positive.
Comparison class: all integer common values a, and all lifts x_i = k_i + N n_i of the
phase labels.
Searched: n_i in -1..1 and a in -N..2N. Written argument that this covers every integer
lift and common value (not a Lean statement): adding N to a and 1 to every n_i changes no
residual, so 0 <= a < N can be assumed; then -N < k_i - a < N for labels 0 <= k_i < N, so
each |k_i + N n_i - a| is smallest at some n_i in -1..1. The closed form N minus the
largest cyclic gap is compared with this search at orders 6 and 12 only; it is not shown
for other orders.
Cost measure: sum over edges of |x_i - a| in units of one N-th of a turn. For two edges
this is the unit-weight cycle cost of WitnessedDifference.CycleL1Minimum on the two-edge
cycle with claims (x1, -x2).

Negative cases, each must be refused: a decoder from weights to mix; a decoder from
(weights, mix) to quad; a decoder from (weights, mix, quad) to Re z1; a claimed cost 1 for
the triple (0, 0, 2) with lifts by whole turns of 6; the rule "equal cost gives equal
intensity" on the named triples; the rule "the two named triples have equal minima over
the common value under each fixed lift". One control shows the lift lattice is part of
the statement: with lifts by 3 (half turns) the triple (0, 0, 2) does reach cost 1.

Source: new code for slice P1 of the study "Three action principles, one witness?"
(2026-11-11). Nothing is copied from a legacy repository.

Bound: Gaussian box -3..3; twelfth roots for two paths; orders 6 and 12 for three paths;
lifts n_i in -1..1; common values a in -N..2N; one named lift and one named pair of
Gaussian-integer pairs for the two reading controls.

Cost of this check: "work units" = pairs, fibre visits and search steps performed (a
count of loop steps, reported in "cost"); it is not a bound for other sizes.

A pass shows: at the stated bounds, zero disagreements with the two laws, the fibre
counts below, the counts 1, 7, 7, 7, 12, 12 for two paths, and for three paths equal
cost with different intensity on the named triples, minima 6 and 5 under the named fixed
lift, and equal readouts on the named pairs outside one unit orbit. A pass does not show:
anything outside the bounds, the closed form at other orders, anything about amplitudes that are not Gaussian integers or roots of
unity of these orders, any statement about a continuum, or that the cost is a physical
action.

Lean module: WitnessedDifference.RelativePhaseWitness (DAG node DER-173). Theorems whose
statements these counts instantiate at the finite bound: weights_do_not_determine_mix,
weights_and_mix_do_not_determine_quad, interference_law, quadrature_law,
three_readouts_decode_relative_phase, two_edge_minimum, three_edge_phi_A,
three_edge_phi_B, three_path_intensities, equal_cost_different_intensity. Differences:
the Lean laws hold for all Gaussian integers and all integer lifts; here they are counted
on a box and on searched lifts.

AuthorityEffect: None; finite integer check. Arithmetic is int only.
"""
from __future__ import annotations

import itertools
import json
import sys

LABEL = "FINITE_COMPUTATION"
BOX = 3
BOUND = ("Gaussian box -3..3 (2401 pairs); twelfth roots, two paths; orders 6 and 12, "
         "three paths; lifts -1..1; common values -N..2N")

EXPECTED = {
    "box_pairs": 2401,
    "interference_law_disagreements": 0,
    "quadrature_law_disagreements": 0,
    "weights_fibres": 100,
    "weights_fibres_mix_not_constant": 81,
    "weights_mix_fibres": 318,
    "weights_mix_fibres_quad_not_constant": 257,
    "three_readout_fibres": 575,
    "three_readout_fibres_relative_data_not_constant": 0,
    "three_readout_fibres_re_z1_not_constant": 565,
    "relative_data_classes": 575,
    "two_path_distinct_densities": 1,
    "two_path_distinct_intensity": 7,
    "two_path_distinct_quadrature": 7,
    "two_path_distinct_cost": 7,
    "two_path_distinct_intensity_quadrature": 12,
    "two_path_distinct_cost_orientation": 12,
    "two_path_cost_vs_closed_form_disagreements": 0,
    "n6_pairs": 36, "n12_pairs": 144,
    "n6_cost_vs_closed_form_disagreements": 0,
    "n12_cost_vs_closed_form_disagreements": 0,
    "n6_distinct_cost": 5, "n12_distinct_cost": 9,
    "n6_distinct_intensity": 6, "n12_distinct_intensity": 16,
    "n6_max_intensities_per_cost": 2, "n12_max_intensities_per_cost": 3,
    "n6_cost_values_with_several_intensities": 1,
    "n12_cost_values_with_several_intensities": 5,
    "n6_eisenstein_vs_cyclotomic_disagreements": 0,
    "witness_A": [2, 3], "witness_B": [2, 4],
    "half_turn_lift_cost_of_A": 1,
    "fixed_lift_minima_first_phase_one_turn": [6, 5],
    "equal_readouts_outside_unit_orbit": 1,
    "refused_claims": 6,
    "cost": 191022,
}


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


def weights(p):
    return (gnorm(p[0]), gnorm(p[1]))


def mix(p):
    return gnorm(gadd(p[0], p[1]))


def quad(p):
    return gnorm(gadd(p[0], gmul(GI, p[1])))


def rel(p):
    """(c, s) = (Re, Im) of conj(z1) z2."""
    return gmul(gconj(p[0]), p[1])


def fibres(points, report, decision):
    """Map each report value to the set of decision values seen on its fibre."""
    out = {}
    for p in points:
        out.setdefault(report(p), set()).add(decision(p))
    return out


def decoder_exists(points, report, decision):
    return all(len(v) == 1 for v in fibres(points, report, decision).values())


def box_census(tally):
    rng = range(-BOX, BOX + 1)
    pts = [((a, b), (c, d)) for a in rng for b in rng for c in rng for d in rng]
    tally[0] += len(pts)
    bad_i = bad_q = 0
    for p in pts:
        w = weights(p)
        c, s = rel(p)
        if mix(p) != w[0] + w[1] + 2 * c:
            bad_i += 1
        if quad(p) != w[0] + w[1] - 2 * s:
            bad_q += 1
    r3 = lambda p: (weights(p), mix(p), quad(p))
    f_w = fibres(pts, weights, mix)
    f_wm = fibres(pts, lambda p: (weights(p), mix(p)), quad)
    f_rel = fibres(pts, r3, lambda p: tuple(2 * t for t in rel(p)))
    f_re = fibres(pts, r3, lambda p: p[0][0])
    tally[0] += 4 * len(pts)
    classes = {(weights(p), rel(p)) for p in pts}
    return pts, {
        "box_pairs": len(pts),
        "interference_law_disagreements": bad_i,
        "quadrature_law_disagreements": bad_q,
        "weights_fibres": len(f_w),
        "weights_fibres_mix_not_constant": sum(1 for v in f_w.values() if len(v) > 1),
        "weights_mix_fibres": len(f_wm),
        "weights_mix_fibres_quad_not_constant": sum(1 for v in f_wm.values() if len(v) > 1),
        "three_readout_fibres": len(f_rel),
        "three_readout_fibres_relative_data_not_constant":
            sum(1 for v in f_rel.values() if len(v) > 1),
        "three_readout_fibres_re_z1_not_constant": sum(1 for v in f_re.values() if len(v) > 1),
        "relative_data_classes": len(classes),
    }


# ---------------------------------------------------------- Z[zeta_12], x^4 = x^2 - 1
def cmul(u, v):
    c = [0] * 7
    for i, a in enumerate(u):
        for j, b in enumerate(v):
            c[i + j] += a * b
    for d in (6, 5, 4):
        c[d - 2] += c[d]
        c[d - 4] -= c[d]
        c[d] = 0
    return tuple(c[:4])


def cadd(u, v):
    return tuple(a + b for a, b in zip(u, v))


ONE = (1, 0, 0, 0)
X = (0, 1, 0, 0)


def zeta12(k):
    out = ONE
    for _ in range(k % 12):
        out = cmul(out, X)
    return out


def intensity12(ks):
    """|sum of zeta_12^k|^2 as an element of Z[zeta_12]; real, so of the form p + q sqrt 3."""
    s = (0, 0, 0, 0)
    t = (0, 0, 0, 0)
    for k in ks:
        s = cadd(s, zeta12(k))
        t = cadd(t, zeta12(-k))
    v = cmul(s, t)
    if v[2] != 0 or v[1] != -2 * v[3]:
        raise AssertionError("intensity is not of the form p + q sqrt 3")
    return v


# ------------------------------------------------------ Eisenstein basis (1, omega)
SIXTH = ((1, 0), (1, 1), (0, 1), (-1, 0), (-1, -1), (0, -1))


def enorm(z):
    return z[0] * z[0] - z[0] * z[1] + z[1] * z[1]


def intensity6_eisenstein(ks):
    a = sum(SIXTH[k % 6][0] for k in ks)
    b = sum(SIXTH[k % 6][1] for k in ks)
    return enorm((a, b))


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


def lifted_cost_closed(ks, n):
    pts = sorted(k % n for k in ks)
    gaps = [pts[i + 1] - pts[i] for i in range(len(pts) - 1)] + [pts[0] + n - pts[-1]]
    return n - max(gaps)


def two_path_census(tally):
    dens, inten, quadr, cost, iq, co = set(), set(), set(), set(), set(), set()
    bad = 0
    for k in range(12):
        d = (cmul(zeta12(0), zeta12(0)), cmul(zeta12(k), zeta12(-k)))
        i_k = intensity12((0, k))
        q_k = intensity12((0, k + 3))
        c_k = lifted_cost_search((0, k), 12, tally)
        if c_k != min(k, 12 - k) or c_k != lifted_cost_closed((0, k), 12):
            bad += 1
        bit = 0 if k in (0, 6) else (1 if k < 6 else -1)
        dens.add(d)
        inten.add(i_k)
        quadr.add(q_k)
        cost.add(c_k)
        iq.add((i_k, q_k))
        co.add((c_k, bit))
    return {
        "two_path_distinct_densities": len(dens),
        "two_path_distinct_intensity": len(inten),
        "two_path_distinct_quadrature": len(quadr),
        "two_path_distinct_cost": len(cost),
        "two_path_distinct_intensity_quadrature": len(iq),
        "two_path_distinct_cost_orientation": len(co),
        "two_path_cost_vs_closed_form_disagreements": bad,
    }


def three_path_census(n, tally):
    unit = 12 // n
    bad = eis_bad = 0
    by_cost = {}
    intens = set()
    for j in range(n):
        for k in range(n):
            ks = (0, j, k)
            c = lifted_cost_search(ks, n, tally)
            if c != lifted_cost_closed(ks, n):
                bad += 1
            v = intensity12(tuple(unit * t for t in ks))
            if n == 6 and v != (intensity6_eisenstein(ks), 0, 0, 0):
                eis_bad += 1
            intens.add(v)
            by_cost.setdefault(c, set()).add(v)
    out = {
        f"n{n}_pairs": n * n,
        f"n{n}_cost_vs_closed_form_disagreements": bad,
        f"n{n}_distinct_cost": len(by_cost),
        f"n{n}_distinct_intensity": len(intens),
        f"n{n}_max_intensities_per_cost": max(len(v) for v in by_cost.values()),
        f"n{n}_cost_values_with_several_intensities":
            sum(1 for v in by_cost.values() if len(v) > 1),
    }
    if n == 6:
        out["n6_eisenstein_vs_cyclotomic_disagreements"] = eis_bad
    return out


def verify_cost_claim(ks, n, claimed, tally, lift=None):
    """Accept a claimed minimum only if the exhaustive search returns it."""
    return lifted_cost_search(ks, n, tally, lift=lift) == claimed


def controls(pts, tally):
    out = {"control_ok": True, "negatives_refused": True}
    refused = 0
    a_triple, b_triple = (0, 0, 2), (0, 1, 2)
    ca = lifted_cost_search(a_triple, 6, tally)
    cb = lifted_cost_search(b_triple, 6, tally)
    ia, ib = intensity6_eisenstein(a_triple), intensity6_eisenstein(b_triple)
    out["witness_A"] = [ca, ia]
    out["witness_B"] = [cb, ib]
    # valid controls: the attained common values of the Lean statements
    out["control_ok"] = (
        edge_cost(a_triple, 0) == 2 and edge_cost(b_triple, 1) == 2
        and verify_cost_claim(a_triple, 6, 2, tally)
        and verify_cost_claim(b_triple, 6, 2, tally)
        and decoder_exists(pts, lambda p: (weights(p), mix(p), quad(p)),
                           lambda p: tuple(2 * t for t in rel(p)))
    )
    tally[0] += len(pts)
    # negative 1: a decoder from weights to mix, on the named pair (1, 1), (1, -1)
    p, q = ((1, 0), (1, 0)), ((1, 0), (-1, 0))
    if weights(p) == weights(q) and mix(p) != mix(q) and not decoder_exists(pts, weights, mix):
        refused += 1
    # negative 2: a decoder from (weights, mix) to quad, on the Lean pair
    p, q = ((3, 4), (5, 0)), ((3, -4), (5, 0))
    if (weights(p), mix(p)) == (weights(q), mix(q)) and quad(p) != quad(q) \
            and not decoder_exists(pts, lambda t: (weights(t), mix(t)), quad):
        refused += 1
    # negative 3: a decoder from the three readouts to Re z1, on (1, 1), (i, i)
    p, q = ((1, 0), (1, 0)), ((0, 1), (0, 1))
    r3 = lambda t: (weights(t), mix(t), quad(t))
    if r3(p) == r3(q) and p[0][0] != q[0][0] and not decoder_exists(pts, r3, lambda t: t[0][0]):
        refused += 1
    tally[0] += 3 * len(pts)
    # negative 4: a claimed cost 1 for (0, 0, 2) with lifts by whole turns
    if not verify_cost_claim(a_triple, 6, 1, tally):
        refused += 1
    # negative 5: the rule "equal cost gives equal intensity"
    if ca == cb and ia != ib:
        refused += 1
    # negative 6: the rule "equal minima over the common value under each fixed lift".
    # First phase lifted by one turn: labels (6, 0, 2) and (6, 1, 2).
    fa = fixed_lift_minimum([a_triple[0] + 6, a_triple[1], a_triple[2]], tally)
    fb = fixed_lift_minimum([b_triple[0] + 6, b_triple[1], b_triple[2]], tally)
    out["fixed_lift_minima_first_phase_one_turn"] = [fa, fb]
    if ca == cb and fa != fb:
        refused += 1
    out["refused_claims"] = refused
    out["negatives_refused"] = refused == 6
    # reading control: equal three readouts on two pairs outside one orbit of the four
    # Gaussian units (they differ by the common phase (3 + 4i)/5, which is not in the carrier)
    p, q = ((5, 0), (5, 0)), ((3, 4), (3, 4))
    orbit = {(gmul(u, p[0]), gmul(u, p[1])) for u in ((1, 0), (0, 1), (-1, 0), (0, -1))}
    out["equal_readouts_outside_unit_orbit"] = int(r3(p) == r3(q) and q not in orbit)
    tally[0] += 2
    # the lift lattice is part of the statement: half-turn lifts reach cost 1
    out["half_turn_lift_cost_of_A"] = lifted_cost_search(a_triple, 6, tally, lift=3)
    return out


def run_checks(expected=EXPECTED):
    tally = [0]
    pts, counts = box_census(tally)
    counts.update(two_path_census(tally))
    for n in (6, 12):
        counts.update(three_path_census(n, tally))
    ctl = controls(pts, tally)
    for key in ("witness_A", "witness_B", "half_turn_lift_cost_of_A", "refused_claims",
                "fixed_lift_minima_first_phase_one_turn", "equal_readouts_outside_unit_orbit"):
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
