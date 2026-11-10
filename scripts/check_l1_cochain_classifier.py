#!/usr/bin/env python3
"""Exact rational cochain classifier and weighted-L1 certificate checker, with
fixtures and adversarial controls. Every figure is FINITE_COMPUTATION.

Layer: operational specification (a checker over supplied data). It is not a
solver for the L1 problem, it searches for no certificate, and it asserts no
cohomology class unless the caller supplies the complete list of 2-cells.

Source (read-only, reconstructed from the stated claims; nothing is copied and no
legacy data file is read): LGGR 0b026fac77076df047bcc77f2dfd6533d9e91f11,
lggr/linear.py (`classify_cochain`, `verify_l1_certificate`), tests/test_linear.py
(wrong annihilator, dual entry outside the box, non-matching primal, negative lower
bound, bad weights, unfilled and filled triangle, missing D1, finite potential search),
and tests/test_stress_multicycle_and_merges.py (the instance formulas of the complete
graph K9 with three tied weight values and of the 6x6 torus grid).
Revision of this file: B14 of the Wave B integration.

Setting. D0 is a matrix with one row per edge and one column per vertex (the
coboundary of 0-cochains), h is a 1-cochain (one rational per edge), D1 is an
optional matrix with one row per 2-cell and one column per edge.

classify_cochain(D0, h, D1=None): exact Gaussian elimination over the RATIONALS
solves D0 x = h.
- EXACT: a potential x exists; it is re-verified by substitution.
- a supplied D1 is checked for D1 D0 = 0 FIRST, on every branch, before any solve
  (the complex is refused with NOT_A_COMPLEX if not, even when h is exact).
- otherwise, with D1 given: CLOSURE_FAILURE when D1 h != 0 and CLOSED_NONEXACT when D1 h = 0.
- otherwise, with D1 = None: NONEXACT_NO_H1_CLAIM (no class is asserted without 2-cells).
Scope. The classifier is over Q. It does not decide integer potentials or integer
torsion: a cochain can be rationally exact and integrally non-exact (fixture
`rational_not_integral`: D0 = [[2]], h = [1], potential 1/2). The H1 label
CLOSED_NONEXACT is valid only if D1 lists ALL 2-cells (admission); a D1 with fewer
rows can move a CLOSURE_FAILURE to CLOSED_NONEXACT, and can also remove a
NOT_A_COMPLEX refusal.

verify_l1_certificate(D0, w, h, x, z): task: lower-bound (and possibly certify the
optimum of) min over potentials x of sum_e w_e |h_e - (D0 x)_e|. Comparison class:
all rational potentials (the dual bound holds for them all). Cost measure: weighted
L1 norm of the residual with strictly positive rational weights w. Conditions, each
with a typed refusal: weights strictly positive; |z_e| <= w_e for every edge;
D0^T z = 0. Then z.h is a lower bound for every potential (weak duality), and the
primal value of the supplied x is recomputed. Equal values give OPTIMALITY_VERIFIED;
otherwise a strictly positive bound gives NONREPAIRABLE (no exact repair: the
optimum is positive, so h is not in the image of D0); otherwise LOWER_BOUND_ONLY.
The certificates are supplied, not searched. Soundness is Omega's
WitnessedDifference.Obstruction.dual_certificate_lower_bound and
matching_certificate_is_optimal; the Lean theorems are stated on Int, and this script works over the
rationals. The passage from rational data to Int by multiplying through a common
denominator is a scaling argument that is not formalised. Nothing is claimed for real data.

Differences from the legacy code:
- the legacy status "LOWER_BOUND_VERIFIED" is split into NONREPAIRABLE (bound > 0) and
  LOWER_BOUND_ONLY (bound <= 0); a negative or zero bound is never read as
  non-repairability;
- the legacy classifier labels a non-exact h NONREPAIRABLE when D1 is None; here that
  case is NONEXACT_NO_H1_CLAIM, and NONREPAIRABLE is only a certificate status;
- an invalid certificate raises a typed Refused here; the legacy returns the status
  INVALID_CERTIFICATE;
- the legacy accepts rational strings such as "1/3"; here strings are refused
  (BAD_ENTRY); an empty D0 is accepted here (vacuous), the legacy rejects an empty D;
- fractional weights, zero optimum and row swap are rebuilt here; the remaining legacy
  tests (budget differences, underdetermined systems, the dense-spine benchmark) are not.

Larger fixtures. K9 (9 vertices, 36 edges, cycle rank 28) and the 6x6 torus grid (36
vertices, 72 edges, cycle rank 37) are rebuilt from the legacy instance formulas. Their
certificates (a potential and a dual vector each) are literals in this file. They were
found once, outside this script, with Omega's exact solver
(code/python/src/wdp/obstruction.py, `exact_quotient_l1`) and are accepted here only
through verify_l1_certificate, which gives OPTIMALITY_VERIFIED with optimum 61/12 for
K9 and 29/20 for the torus. The same two values stand in the legacy receipt
receipts/higher_genus_l1_benchmark.json. The legacy tests of these instances assert the
edge and cycle counts, the status OPTIMALITY_VERIFIED, a zero duality gap, a positive
optimum and a time limit; they do not assert the value.
For K9 the zero potential is optimal, so the optimum equals the weighted L1 norm of h.

Arithmetic: Fraction only; int and Fraction inputs accepted, float (and bool) refused.
Standard library only. Usage: python3 scripts/check_l1_cochain_classifier.py [--json]
"""
from __future__ import annotations

import argparse
import itertools
import json
import sys
from fractions import Fraction

F = Fraction


class Refused(Exception):
    """Typed refusal: `code` names the violated condition."""

    def __init__(self, code, detail=""):
        super().__init__(f"{code}: {detail}" if detail else code)
        self.code = code
        self.detail = detail


# ---------------------------------------------------------------- input hygiene

def _q(v, where):
    if isinstance(v, bool) or isinstance(v, float):
        raise Refused("FLOAT_INPUT", f"{where} is {type(v).__name__}")
    if isinstance(v, (int, Fraction)):
        return F(v)
    raise Refused("BAD_ENTRY", f"{where} has type {type(v).__name__}")


def _vec(v, where):
    return [_q(a, f"{where}[{i}]") for i, a in enumerate(v)]


def _mat(M, where, cols=None):
    rows = [_vec(r, f"{where}[{i}]") for i, r in enumerate(M)]
    if rows and cols is None:
        cols = len(rows[0])
    for i, r in enumerate(rows):
        if len(r) != cols:
            raise Refused("SHAPE", f"{where} row {i} has {len(r)} entries, expected {cols}")
    return rows


def _apply(M, v):
    return [sum((a * b for a, b in zip(r, v)), F(0)) for r in M]


def _apply_t(M, v, ncols):
    return [sum((M[i][j] * v[i] for i in range(len(M))), F(0)) for j in range(ncols)]


# ---------------------------------------------------------------- elimination

def _solve(A, b, ncols):
    """Exact solution of A x = b (free variables set to 0), or None if inconsistent."""
    M = [row[:] + [bi] for row, bi in zip(A, b)]
    pivots = []
    r = 0
    for c in range(ncols):
        p = next((i for i in range(r, len(M)) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        inv = 1 / M[r][c]
        M[r] = [a * inv for a in M[r]]
        for i in range(len(M)):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [a - f * s for a, s in zip(M[i], M[r])]
        pivots.append(c)
        r += 1
    if any(row[-1] != 0 and all(a == 0 for a in row[:-1]) for row in M):
        return None
    x = [F(0)] * ncols
    for row_i, c in enumerate(pivots):
        x[c] = M[row_i][-1]
    return x


def check_potential(D0, h, x):
    """Refuse unless D0 x = h holds exactly (a forged EXACT claim is caught here)."""
    D0 = _mat(D0, "D0")
    h = _vec(h, "h")
    x = _vec(x, "x")
    n = len(D0[0]) if D0 else 0
    if len(x) != n or len(h) != len(D0):
        raise Refused("SHAPE", "potential or cochain length")
    if _apply(D0, x) != h:
        raise Refused("FORGED_POTENTIAL", "D0 x != h")
    return True


def classify_cochain(D0, h, D1=None):
    D0 = _mat(D0, "D0")
    h = _vec(h, "h")
    n = len(D0[0]) if D0 else 0
    if len(h) != len(D0):
        raise Refused("SHAPE", "h length differs from the number of rows of D0")
    if D1 is not None:
        D1 = _mat(D1, "D1", cols=len(D0))
        for row in D1:
            comp = _apply_t(D0, row, n)  # (row^T D0)
            if any(comp):
                raise Refused("NOT_A_COMPLEX", "D1 D0 != 0")
    x = _solve(D0, h, n)
    if x is not None:
        check_potential(D0, h, x)
        return {"label": "EXACT", "potential": x}
    if D1 is None:
        return {"label": "NONEXACT_NO_H1_CLAIM", "potential": None}
    closure = _apply(D1, h)
    if any(closure):
        return {"label": "CLOSURE_FAILURE", "potential": None, "D1h": closure}
    return {"label": "CLOSED_NONEXACT", "potential": None, "D1h": closure}


# ---------------------------------------------------------------- certificate

def verify_l1_certificate(D0, w, h, x, z):
    D0 = _mat(D0, "D0")
    m = len(D0)
    n = len(D0[0]) if D0 else 0
    w = _vec(w, "w")
    h = _vec(h, "h")
    x = _vec(x, "x")
    z = _vec(z, "z")
    if not (len(w) == len(h) == len(z) == m) or len(x) != n:
        raise Refused("SHAPE", "lengths of w, h, z, x against D0")
    if any(a <= 0 for a in w):
        raise Refused("BAD_WEIGHT", "weights must be strictly positive")
    if any(abs(a) > b for a, b in zip(z, w)):
        raise Refused("DUAL_OUT_OF_BOX", "|z_e| > w_e for some edge")
    if any(_apply_t(D0, z, n)):
        raise Refused("NOT_ANNIHILATOR", "D0^T z != 0")
    bound = sum((a * b for a, b in zip(z, h)), F(0))
    Dx = _apply(D0, x)
    primal = sum((we * abs(he - d) for we, he, d in zip(w, h, Dx)), F(0))
    if primal == bound:
        status = "OPTIMALITY_VERIFIED"
    elif bound > 0:
        status = "NONREPAIRABLE"
    else:
        status = "LOWER_BOUND_ONLY"
    return {"status": status, "lower_bound": bound, "primal_value": primal,
            "nonrepairable": bound > 0}


# ---------------------------------------------------------------- fixtures

# Triangle: vertices 0,1,2; edges (0,1),(1,2),(0,2); (D0 x)_(a,b) = x_b - x_a.
TRI_D0 = [[-1, 1, 0], [0, -1, 1], [-1, 0, 1]]
TRI_H = [1, 0, 0]            # unit cochain
TRI_W = [1, 1, 1]
TRI_Z = [1, 1, -1]           # the oriented cycle, in the box and annihilating D0^T
TRI_D1_FILLED = [[1, 1, -1]]  # the single 2-cell, D1 D0 = 0
TRI_D1_UNFILLED = []          # no 2-cells listed

# Square: vertices 0..3; edges (0,1),(1,2),(2,3),(0,3).
SQ_D0 = [[-1, 1, 0, 0], [0, -1, 1, 0], [0, 0, -1, 1], [-1, 0, 0, 1]]
SQ_H = [1, 1, 1, 0]
SQ_W = [2, 1, 3, 1]
SQ_Z = [1, 1, 1, -1]
SQ_X = [0, 1, -1, 0]          # residual (0,3,0,0), value 3 = z.h


def _incidence(n, edges):
    """D0 of a directed graph: row (a, b) has -1 at a and +1 at b."""
    rows = []
    for a, b in edges:
        row = [0] * n
        row[a] -= 1
        row[b] += 1
        rows.append(row)
    return rows


def k9_instance():
    """Complete graph on 9 vertices, edges (i, j) with i < j in lexicographic order,
    weight one of 1/3, 1/2, 1 by (i + j) mod 3. Returns (D0, w, h)."""
    edges = [(i, j) for i in range(9) for j in range(i + 1, 9)]
    tied = (F(1, 3), F(1, 2), F(1))
    w = [tied[(i + j) % 3] for i, j in edges]
    h = [F((i - j) % 4 - 1, 2) if (i + j) % 2 == 0 else F(0) for i, j in edges]
    return _incidence(9, edges), w, h


def torus6_instance():
    """6x6 torus grid: vertex (r, c) has index 6 r + c; for each vertex the edge to its
    right neighbour, then the edge to its lower neighbour, indices mod 6.
    Returns (D0, w, h)."""
    n = 6
    edges, w, h = [], [], []
    for r in range(n):
        for c in range(n):
            u = n * r + c
            edges.append((u, n * r + (c + 1) % n))
            w.append(F(1, 2) if (r + c) % 2 == 0 else F(1, 4))
            h.append(F(1, 3) if r == c else F(0))
            edges.append((u, n * ((r + 1) % n) + c))
            w.append(F(1, 2) if (r * c) % 2 == 0 else F(1, 4))
            h.append(F(-1, 5) if r + c == 5 else F(0))
    return _incidence(n * n, edges), w, h


def _fracs(text):
    return [F(t) for t in text.split()]


# Supplied certificates (see "Larger fixtures" in the module docstring).
K9_X = [0] * 9
K9_Z = _fracs(
    "1/2 1 1/6 -1/2 -1/2 1/3 0 -1 -1/3 1/2 -2/3 -1/3 "
    "1/2 1 -1/6 0 1/3 1/2 -1 1/3 1/2 0 1 1/6 "
    "-1/2 0 -1/3 1/2 -2/3 -1/3 0 1/3 0 -1/2 1 0")
K9_OPT = F(61, 12)
TORUS6_X = [F(1, 5) if i in (15, 30) else F(0) for i in range(36)]
TORUS6_Z = _fracs(
    "1/2 -1/2 0 1/2 0 -1/2 0 -1/4 -1/4 -1/4 1/4 -1/2 "
    "-1/4 -1/2 1/2 -1/4 0 0 0 -1/4 1/4 -1/2 -1/4 0 "
    "1/4 -1/2 1/4 -1/4 1/2 -1/4 1/4 0 1/4 -1/2 1/4 0 "
    "0 -1/2 0 -1/4 1/4 -1/2 1/2 -1/4 0 0 0 0 "
    "0 -1/2 1/4 -1/2 0 -1/4 0 -1/4 1/2 -1/2 0 1/2 "
    "1/4 -1/4 -1/4 0 0 -1/2 0 -1/4 0 -1/2 1/2 0")
TORUS6_OPT = F(29, 20)


def _brute_min(D0, w, h, fixed0, span, step):
    """Independent search: least weighted L1 residual over potentials with x_0 = 0 and
    the other entries in [-span, span] on a grid of the given step."""
    n = len(D0[0])
    k = int(span / step)
    grid = [step * i for i in range(-k, k + 1)]
    best = None
    for rest in itertools.product(grid, repeat=n - 1):
        x = [F(0)] + list(rest)
        val = sum((we * abs(he - d) for we, he, d in zip(w, h, _apply(D0, x))), F(0))
        best = val if best is None or val < best else best
    return best


def _expect_refusal(code, fn):
    try:
        fn()
    except Refused as e:
        return e.code == code, e.code
    return False, "ACCEPTED"


def build_cases():
    """Each case: (name, kind, expectation text, callable returning (ok, observed))."""
    cases = []

    def add(name, kind, expect, fn):
        cases.append((name, kind, expect, fn))

    def cls(D0, h, D1, label, potential=None):
        def run():
            r = classify_cochain(D0, h, D1)
            ok = r["label"] == label and (potential is None or r["potential"] == potential)
            return ok, r["label"]
        return run

    def cert(args, status, bound, primal):
        def run():
            r = verify_l1_certificate(*args)
            ok = (r["status"] == status and r["lower_bound"] == bound
                  and r["primal_value"] == primal)
            return ok, r["status"]
        return run

    # valid fixtures
    add("triangle_unfilled_closed_nonexact", "valid", "CLOSED_NONEXACT",
        cls(TRI_D0, TRI_H, TRI_D1_UNFILLED, "CLOSED_NONEXACT"))
    add("triangle_filled_closure_failure", "valid", "CLOSURE_FAILURE",
        cls(TRI_D0, TRI_H, TRI_D1_FILLED, "CLOSURE_FAILURE"))
    add("triangle_missing_D1_no_h1_claim", "valid", "NONEXACT_NO_H1_CLAIM",
        cls(TRI_D0, TRI_H, None, "NONEXACT_NO_H1_CLAIM"))
    add("exact_cochain_with_potential", "valid", "EXACT",
        cls(TRI_D0, [1, 2, 3], TRI_D1_FILLED, "EXACT", [F(-3), F(-2), F(0)]))  # free vertex 2 set to 0
    add("rational_not_integral", "valid", "EXACT with potential 1/2 (not integral)",
        cls([[2]], [1], None, "EXACT", [F(1, 2)]))
    add("triangle_certificate_optimum_1", "valid", "OPTIMALITY_VERIFIED, bound = primal = 1",
        cert((TRI_D0, TRI_W, TRI_H, [0, 0, 0], TRI_Z), "OPTIMALITY_VERIFIED", F(1), F(1)))
    add("square_certificate_optimum_3", "valid", "OPTIMALITY_VERIFIED, bound = primal = 3",
        cert((SQ_D0, SQ_W, SQ_H, SQ_X, SQ_Z), "OPTIMALITY_VERIFIED", F(3), F(3)))
    add("square_unfilled_closed_nonexact", "valid", "CLOSED_NONEXACT",
        cls(SQ_D0, SQ_H, [], "CLOSED_NONEXACT"))

    def brute(D0, w, h, optimum, span, step):
        def run():
            best = _brute_min(D0, w, h, 0, span, step)
            return best == optimum, str(best)
        return run
    add("triangle_search_half_grid", "valid", "no potential on the 1/2-grid in [-3,3] beats 1",
        brute(TRI_D0, TRI_W, TRI_H, F(1), F(3), F(1, 2)))
    add("square_search_integer_box", "valid", "no potential in the integer box [-4,4] beats 3",
        brute(SQ_D0, SQ_W, SQ_H, F(3), F(4), F(1)))

    add("fractional_weights_exact", "valid", "OPTIMALITY_VERIFIED, optimum 1/3",
        cert((TRI_D0, [F(1, 3)] * 3, TRI_H, [0, 0, 0], [F(1, 3), F(1, 3), F(-1, 3)]),
             "OPTIMALITY_VERIFIED", F(1, 3), F(1, 3)))
    add("exact_repair_zero_optimum", "valid", "OPTIMALITY_VERIFIED, optimum 0",
        cert((TRI_D0, TRI_W, [1, 1, 2], [0, 1, 2], [0, 0, 0]),
             "OPTIMALITY_VERIFIED", F(0), F(0)))
    add("row_swap_needed", "valid", "EXACT with potential (1/2, 1/2)",
        cls([[0, 2], [1, 1]], [1, 1], None, "EXACT", [F(1, 2), F(1, 2)]))

    # K9 with tied weights and the 6x6 torus grid (supplied certificates)
    k9_D0, k9_w, k9_h = k9_instance()
    t6_D0, t6_w, t6_h = torus6_instance()
    add("k9_tied_weights_certificate_optimum_61_12", "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 61/12",
        cert((k9_D0, k9_w, k9_h, K9_X, K9_Z), "OPTIMALITY_VERIFIED", K9_OPT, K9_OPT))
    add("torus6_certificate_optimum_29_20", "valid",
        "OPTIMALITY_VERIFIED, bound = primal = 29/20",
        cert((t6_D0, t6_w, t6_h, TORUS6_X, TORUS6_Z), "OPTIMALITY_VERIFIED",
             TORUS6_OPT, TORUS6_OPT))
    add("k9_no_2cells_closed_nonexact", "valid", "CLOSED_NONEXACT",
        cls(k9_D0, k9_h, [], "CLOSED_NONEXACT"))
    add("torus6_no_2cells_closed_nonexact", "valid", "CLOSED_NONEXACT",
        cls(t6_D0, t6_h, [], "CLOSED_NONEXACT"))

    # nonrepairable but not matching, and downgrades
    add("nonmatching_primal_gives_nonrepairable_not_optimal", "adversarial",
        "primal 3 != bound 1: NONREPAIRABLE, optimum not verified",
        cert((TRI_D0, TRI_W, TRI_H, [1, 0, 0], TRI_Z), "NONREPAIRABLE", F(1), F(3)))
    add("zero_bound_not_nonrepairable", "adversarial", "bound 0: LOWER_BOUND_ONLY",
        cert((TRI_D0, TRI_W, TRI_H, [0, 0, 0], [0, 0, 0]), "LOWER_BOUND_ONLY", F(0), F(1)))
    add("negative_bound_not_nonrepairable", "adversarial", "bound -1: LOWER_BOUND_ONLY",
        cert((TRI_D0, TRI_W, TRI_H, [0, 0, 0], [-1, -1, 1]), "LOWER_BOUND_ONLY", F(-1), F(1)))
    add("torus6_zero_potential_not_optimal", "adversarial",
        "primal 8/5 != bound 29/20: NONREPAIRABLE, optimum not verified",
        cert((t6_D0, t6_w, t6_h, [0] * 36, TORUS6_Z), "NONREPAIRABLE", TORUS6_OPT, F(8, 5)))

    # refusals, one violated condition each
    def ref(code, fn):
        return lambda: _expect_refusal(code, fn)

    add("wrong_annihilator", "adversarial", "NOT_ANNIHILATOR",
        ref("NOT_ANNIHILATOR", lambda: verify_l1_certificate(
            TRI_D0, TRI_W, TRI_H, [0, 0, 0], [1, 0, 0])))
    add("dual_entry_outside_box", "adversarial", "DUAL_OUT_OF_BOX",
        ref("DUAL_OUT_OF_BOX", lambda: verify_l1_certificate(
            TRI_D0, TRI_W, TRI_H, [0, 0, 0], [2, 2, -2])))
    add("zero_weight_with_zero_dual", "adversarial",
        "BAD_WEIGHT (z = 0, so only the weight check stands in the way)",
        ref("BAD_WEIGHT", lambda: verify_l1_certificate(
            TRI_D0, [1, 0, 1], TRI_H, [0, 0, 0], [0, 0, 0])))
    k9_z_moved = K9_Z[:2] + [F(1, 3)] + K9_Z[3:]   # edge (0,3): 1/6 -> 1/3, weight 1/3
    add("k9_dual_one_entry_moved_in_box", "adversarial",
        "NOT_ANNIHILATOR (the moved entry stays in the box)",
        ref("NOT_ANNIHILATOR", lambda: verify_l1_certificate(
            k9_D0, k9_w, k9_h, K9_X, k9_z_moved)))
    add("torus6_dual_doubled", "adversarial",
        "DUAL_OUT_OF_BOX (twice the dual still annihilates D0^T)",
        ref("DUAL_OUT_OF_BOX", lambda: verify_l1_certificate(
            t6_D0, t6_w, t6_h, TORUS6_X, [2 * a for a in TORUS6_Z])))
    add("short_dual_vector", "adversarial", "SHAPE",
        ref("SHAPE", lambda: verify_l1_certificate(
            TRI_D0, TRI_W, TRI_H, [0, 0, 0], [1, 1])))
    add("ragged_D0", "adversarial", "SHAPE",
        ref("SHAPE", lambda: classify_cochain([[1, 0], [1]], [1, 1])))
    add("string_entry", "adversarial", "BAD_ENTRY",
        ref("BAD_ENTRY", lambda: classify_cochain([["1/3"]], [1])))
    add("zero_weight", "adversarial", "BAD_WEIGHT",
        ref("BAD_WEIGHT", lambda: verify_l1_certificate(
            TRI_D0, [1, 0, 1], TRI_H, [0, 0, 0], TRI_Z)))
    add("negative_weight", "adversarial", "BAD_WEIGHT",
        ref("BAD_WEIGHT", lambda: verify_l1_certificate(
            TRI_D0, [1, -1, 1], TRI_H, [0, 0, 0], TRI_Z)))
    add("float_in_dual", "adversarial", "FLOAT_INPUT",
        ref("FLOAT_INPUT", lambda: verify_l1_certificate(
            TRI_D0, TRI_W, TRI_H, [0, 0, 0], [1.0, 1, -1])))
    add("float_in_cochain", "adversarial", "FLOAT_INPUT",
        ref("FLOAT_INPUT", lambda: classify_cochain(TRI_D0, [1, 0.0, 0], None)))
    add("float_in_boundary_matrix", "adversarial", "FLOAT_INPUT",
        ref("FLOAT_INPUT", lambda: classify_cochain([[2.0]], [1], None)))
    add("D1_not_annihilating_D0", "adversarial", "NOT_A_COMPLEX",
        ref("NOT_A_COMPLEX", lambda: classify_cochain(TRI_D0, TRI_H, [[1, 0, 0]])))
    add("forged_potential", "adversarial", "FORGED_POTENTIAL",
        ref("FORGED_POTENTIAL", lambda: check_potential(TRI_D0, [1, 2, 3], [0, 1, 2])))
    return cases


def run_all():
    out = []
    for name, kind, expect, fn in build_cases():
        try:
            ok, observed = fn()
        except Refused as e:  # a valid control must not be refused
            ok, observed = False, "REFUSED " + e.code
        out.append({"case": name, "kind": kind, "expected": expect,
                    "observed": observed, "ok": bool(ok)})
    return out


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true", help="print a machine-readable report")
    args = ap.parse_args(argv)
    results = run_all()
    failed = [r for r in results if not r["ok"]]
    valid = [r for r in results if r["kind"] == "valid"]
    adv = [r for r in results if r["kind"] == "adversarial"]
    summary = {"valid": len(valid), "valid_accepted": sum(r["ok"] for r in valid),
               "adversarial": len(adv), "adversarial_refused": sum(r["ok"] for r in adv),
               "failed": [r["case"] for r in failed], "label": "FINITE_COMPUTATION"}
    if args.json:
        print(json.dumps({"cases": results, "summary": summary}, indent=1, sort_keys=True))
    else:
        for r in results:
            print(f"{'OK  ' if r['ok'] else 'FAIL'} [{r['kind']}] {r['case']}: "
                  f"expected {r['expected']}; observed {r['observed']}")
        print(f"SUMMARY: {summary['valid_accepted']}/{summary['valid']} valid controls accepted, "
              f"{summary['adversarial_refused']}/{summary['adversarial']} adversarial controls "
              f"refused or downgraded, {'PASS' if not failed else 'FAIL'}")
    return 0 if not failed else 1


if __name__ == "__main__":
    sys.exit(main())
