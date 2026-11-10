#!/usr/bin/env python3
"""Exact check of contextual fraction (CF) against minimal negative mass (N_min)
on Bell-type tables. Every figure printed is labelled FINITE_COMPUTATION.

Sources (read-only references, reconstructed from stated formulas, nothing copied
and no legacy data file is loaded):
- CW  15df75f8c153e30a7f5902447fef7e310ed10b2d, paper 003 (bell positive
  extensions and projection residuals): code/bell_certificates.py (`check`,
  `isotropic`), Theorem 19 (five settings per party, state Phi+, directions given
  below), and papers/research/2026_10_23_rsi_review/supplied_packet/
  reproduce_findings.py (`contextual_fraction_is_not_general_l1_half`).
- LGGR 0b026fac77076df047bcc77f2dfd6533d9e91f11, paper lggr_vii: code/lggr_vii_core.py
  (`build_pstar_behavior`, `symmetric_family_measures`,
  `constructive_cf_from_signed_extension`), lean4/LggrVII.lean. The legacy CF and
  N_min values are hard-coded there; here they are COMPUTED by exact simplex.

Definitions.
- A table is a no-signalling behaviour on a measurement scenario: variables
  (party-setting pairs) with finite outcome sets, a list of contexts (tuples of
  variables, one setting per party in a Bell scenario), and for each context a
  probability distribution over joint outcomes. Nonnegativity, normalisation per
  context and no-signalling (any two contexts agree on the marginal over their
  common variables) are verified FIRST; otherwise the table is refused.
- Local (noncontextual) part: deterministic global assignments (one outcome per
  variable). Packing: maximise sum_g q_g subject to q >= 0 and, for every cell
  (context, outcome), the sum of q_g over assignments consistent with the cell
  is at most p(cell). CF := 1 - packing. Standard form for the repository
  solver (minimise c.x s.t. A x = b, x >= 0): x = (q, slack), c = (-1, 0).
- Minimal negative mass: p = M (q_plus - q_minus) cell by cell with q_plus,
  q_minus >= 0; N_min := min sum q_minus. Standard form: x = (q_plus, q_minus),
  c = (0, 1), A = (M, -M).
- Certification. `wdp.obstruction.solve_standard_lp` returns a primal solution
  and an empty `dual`; the primal is checked by `verify_standard_lp`. The dual
  certificate is obtained here by solving the dual LP with the same solver (cut
  generation over the columns of A, inside a box that is checked not to bind)
  and is verified by this script with exact arithmetic.
  Dual convention (solver sign convention, min c.x, A x = b, x >= 0): y is
  dual feasible when A^T y <= c componentwise (y free), and its value is b.y.
  Weak duality gives c.x >= b.y for every feasible pair, so equal values
  certify both optima.
- Disjoint PR boxes (reproduce_findings.py): one PR box on contexts
  (0,2),(0,3),(1,2),(1,3) with signs (1,1,1,-1), cell value 1/2 when the
  outcome-equality sign matches. The legacy L1 measure is the L1 distance in
  cells to the uniform mixture of the 8 assignments with CHSH score 2; it is
  reproduced exactly, and the exact L1 distance to the whole local set is also
  computed by LP with a certified dual. The pair uses 8 contexts on 8 variables.

Not checked: quantum realisability of any table. Nothing here uses the GHZ rnd2
point of LggrVII.lean (out of scope). Standard library plus `wdp` only; exact
Fractions throughout, deterministic.

Five-setting case (1024 assignments, 100 cells). Solving it from scratch with the
repository solver takes about 2.5 minutes (--full), so the default run instead
re-verifies, with exact arithmetic against LPs rebuilt from the formulas, the primal
and dual certificates stored in docs/cf_negative_mass_fixture.json (under 1 s).
--write-fixture carries that entry over after the same verification; --full
re-solves it and requires the stored certificates to equal the fresh ones.
In the default mode the five-setting entry of a regenerated fixture is therefore
built from the stored certificates: byte-identical regeneration says nothing new
about that entry, and its soundness rests on `five_from_stored`, which rebuilds
both LPs from the formulas and accepts the stored vectors only through
`verify_primal` and `verify_dual`. The stored certificates are read from the
--fixture path when that file exists, otherwise from the committed fixture; a
malformed or forged stored certificate is reported as a failed certificate.

Usage: python3 scripts/check_cf_negative_mass.py [--write-fixture] [--full] [--fixture PATH]
Exit status 0 exactly when every pinned value, certificate, negative control and
the stored fixture agree.
"""
from __future__ import annotations

import argparse
import hashlib
import itertools
import json
import sys
import time
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT.joinpath("code", "python", "src")))

from wdp.obstruction import (LinearProgramSolution, solve_standard_lp,  # noqa: E402
                             verify_standard_lp)

LABEL = "FINITE_COMPUTATION"
FIXTURE = ROOT.joinpath("docs", "cf_negative_mass_fixture.json")
ZERO = Fraction(0)
ONE = Fraction(1)


class TableError(ValueError):
    """A table was refused (inexact entry, negative, not normalised, signalling)."""


class CertificateError(ValueError):
    """An LP certificate failed an exact check."""


def fr(a: int, b: int = 1) -> Fraction:
    return Fraction(a, b)


def exact(v: object) -> Fraction:
    """Accept only int or Fraction (bool and every other number type is refused)."""
    if type(v) is Fraction:
        return v
    if type(v) is int:
        return Fraction(v, 1)
    raise TableError("non-exact entry refused: " + repr(v))


def fstr(x: Fraction) -> str:
    return f"{x.numerator}/{x.denominator}"


# ---------------------------------------------------------------------------
# Scenarios and tables
# ---------------------------------------------------------------------------

class Scenario:
    """variables[i] = number of outcomes of variable i; contexts = tuple of tuples
    of variable indices."""

    def __init__(self, variables, contexts):
        self.variables = tuple(variables)
        self.contexts = tuple(tuple(c) for c in contexts)

    def outcomes(self, ci):
        return list(itertools.product(*[range(self.variables[v]) for v in self.contexts[ci]]))

    def cells(self):
        return [(ci, o) for ci in range(len(self.contexts)) for o in self.outcomes(ci)]

    def assignments(self):
        return list(itertools.product(*[range(k) for k in self.variables]))


def bell_scenario(settings):
    """Binary-outcome Bell scenario; settings[k] = number of settings of party k."""
    offsets, n = [], 0
    for s in settings:
        offsets.append(n)
        n += s
    contexts = [tuple(off + x for off, x in zip(offsets, xs))
                for xs in itertools.product(*[range(s) for s in settings])]
    return Scenario([2] * n, contexts)


def check_table(sc: Scenario, table: dict) -> dict:
    """Nonnegativity, normalisation per context, no-signalling. Returns the table
    with exact Fractions, or raises TableError."""
    t = {}
    for ci, o in sc.cells():
        if (ci, o) not in table:
            raise TableError(f"missing cell {(ci, o)}")
        t[(ci, o)] = exact(table[(ci, o)])
    if len(table) != len(t):
        raise TableError("unexpected extra cells")
    for key, v in t.items():
        if v < 0:
            raise TableError(f"negative probability at {key}")
    for ci in range(len(sc.contexts)):
        if sum(t[(ci, o)] for o in sc.outcomes(ci)) != 1:
            raise TableError(f"context {ci} is not normalised")
    for c1, c2 in itertools.combinations(range(len(sc.contexts)), 2):
        v1, v2 = sc.contexts[c1], sc.contexts[c2]
        common = [v for v in v1 if v in v2]
        if not common:
            continue
        i1 = [v1.index(v) for v in common]
        i2 = [v2.index(v) for v in common]
        m1, m2 = {}, {}
        for o in sc.outcomes(c1):
            k = tuple(o[i] for i in i1)
            m1[k] = m1.get(k, ZERO) + t[(c1, o)]
        for o in sc.outcomes(c2):
            k = tuple(o[i] for i in i2)
            m2[k] = m2.get(k, ZERO) + t[(c2, o)]
        if m1 != m2:
            raise TableError(f"signalling between contexts {c1} and {c2}")
    return t


def incidence(sc: Scenario):
    """0-1 matrix: rows = cells, columns = deterministic assignments."""
    cells, assigns = sc.cells(), sc.assignments()
    rows = []
    for ci, o in cells:
        vs = sc.contexts[ci]
        rows.append([1 if all(g[v] == oo for v, oo in zip(vs, o)) else 0 for g in assigns])
    return cells, assigns, rows


# ---------------------------------------------------------------------------
# Tables
# ---------------------------------------------------------------------------

def isotropic_chsh(v: Fraction):
    """p_v(a,b|x,y) = (1 + v a b (-1)^(xy)) over 4, a = (-1)^o1, b = (-1)^o2."""
    sc = bell_scenario((2, 2))
    t = {}
    for ci, (x, y) in enumerate(((0, 2), (0, 3), (1, 2), (1, 3))):
        xx, yy = x, y - 2
        for o1, o2 in sc.outcomes(ci):
            ab = 1 if (o1 + o2) % 2 == 0 else -1
            xy = -1 if xx * yy == 1 else 1
            t[(ci, (o1, o2))] = Fraction(1 + v * ab * xy, 4)
    return sc, t


def mermin_chi(x, y, z):
    if (x, y, z) == (0, 0, 0):
        return -1
    if (x, y, z) in ((0, 1, 1), (1, 0, 1), (1, 1, 0)):
        return 1
    return 0


def mermin_family(kind: str, v: Fraction = Fraction(5, 8)):
    """Three parties, two settings, binary outcomes. kind 'Q' is the isotropic
    Mermin behaviour (1 + v chi (-1)^(a+b+c)) over 8; kind 'pstar' is
    (1/6) W + (1/3) l63 + (5/12) G + (1/12) Q_{5/8}, rebuilt from the formula of
    build_pstar_behavior: W uniform (1/4) on even-parity triples; l63 puts mass 1
    on (1,1,1); G is uniform on odd-parity triples at setting (0,0,0) and on
    even-parity triples elsewhere."""
    sc = bell_scenario((2, 2, 2))
    t = {}
    for ci, (x, y, z) in enumerate(itertools.product((0, 1), repeat=3)):
        chi = mermin_chi(x, y, z)
        for a, b, c in sc.outcomes(ci):
            par = (a + b + c) % 2
            sgn = 1 if par == 0 else -1
            q = Fraction(1 + v * chi * sgn, 8)
            if kind == "Q":
                t[(ci, (a, b, c))] = q
                continue
            w = Fraction(1, 4) if par == 0 else ZERO
            l63 = ONE if (a, b, c) == (1, 1, 1) else ZERO
            if (x, y, z) == (0, 0, 0):
                g = Fraction(1, 4) if par == 1 else ZERO
            else:
                g = Fraction(1, 4) if par == 0 else ZERO
            t[(ci, (a, b, c))] = (Fraction(1, 6) * w + Fraction(1, 3) * l63
                                  + Fraction(5, 12) * g + Fraction(1, 12) * q)
    return sc, t


FIVE_A = ((185, 0), (148, 111), (57, 176), (-57, 176), (-148, 111))
FIVE_B = ((175, 60), (111, 148), (0, 185), (-111, 148), (-175, 60))


def five_setting():
    """CW paper 003 Theorem 19: |Phi+>, five binary measurements per party, planar
    observable zZ + xX with (z,x) = FIVE_A[i]/185 and FIVE_B[j]/185 (each of unit
    squared norm, checked here); p(a,b|x,y) = (1 + a b A_x.B_y) over 4 for all 25
    context pairs and all four outcome cells."""
    for z, x in FIVE_A + FIVE_B:
        if z * z + x * x != 185 * 185:
            raise TableError("direction is not of unit norm")
    sc = bell_scenario((5, 5))
    t = {}
    for ci, (x, y) in enumerate(itertools.product(range(5), repeat=2)):
        dot = Fraction(FIVE_A[x][0] * FIVE_B[y][0] + FIVE_A[x][1] * FIVE_B[y][1], 185 * 185)
        for o1, o2 in sc.outcomes(ci):
            ab = 1 if (o1 + o2) % 2 == 0 else -1
            t[(ci, (o1, o2))] = Fraction(1 + ab * dot, 4)
    return sc, t


PR_CONTEXTS = ((0, 2), (0, 3), (1, 2), (1, 3))
PR_SIGNS = (1, 1, 1, -1)


def pr_boxes(copies: int):
    """One or two disjoint PR boxes (variables 4 per box, 4 contexts per box)."""
    contexts = []
    for k in range(copies):
        contexts += [tuple(v + 4 * k for v in c) for c in PR_CONTEXTS]
    sc = Scenario([2] * (4 * copies), contexts)
    t = {}
    for ci in range(len(contexts)):
        sign = PR_SIGNS[ci % 4]
        for x, y in sc.outcomes(ci):
            t[(ci, (x, y))] = Fraction(1, 2) if (1 if x == y else -1) == sign else ZERO
    return sc, t


# ---------------------------------------------------------------------------
# Exact LPs with primal and dual certificates
# ---------------------------------------------------------------------------

def verify_dual(costs, matrix, rhs, y, value) -> bool:
    """Dual feasibility A^T y <= c componentwise (y free) and b.y == value."""
    m, n = len(matrix), len(costs)
    if len(y) != m or len(rhs) != m:
        return False
    for v in y:
        if type(v) is not Fraction:
            return False
    acc = [ZERO] * n
    for i, row in enumerate(matrix):
        yi = y[i]
        if yi == 0:
            continue
        for j, a in enumerate(row):
            if a:
                acc[j] += a * yi
    if any(acc[j] > costs[j] for j in range(n)):
        return False
    return sum(rhs[i] * y[i] for i in range(m)) == value


def _independent_columns(matrix, order):
    """Greedy exact selection of linearly independent columns, in the given order."""
    m = len(matrix)
    pivots = []  # (pivot_row, reduced vector)
    chosen = []
    for j in order:
        v = [matrix[i][j] for i in range(m)]
        for pr, w in pivots:
            if v[pr] != 0:
                f = v[pr]
                v = [x - f * y for x, y in zip(v, w)]
        pr = next((i for i in range(m) if v[i] != 0), None)
        if pr is None:
            continue
        f = v[pr]
        inv = Fraction(f.denominator, f.numerator)
        pivots.append((pr, [x * inv for x in v]))
        chosen.append(j)
        if len(chosen) == m:
            break
    return chosen


def _solve_transposed(matrix, costs, cols, m):
    """Some y with sum_i matrix[i][j] y_i = costs[j] for j in cols (free variables 0)."""
    r = len(cols)
    rows = [[matrix[i][j] for i in range(m)] + [costs[j]] for j in cols]
    pivcols = []
    ri = 0
    for c in range(m):
        pr = next((k for k in range(ri, r) if rows[k][c] != 0), None)
        if pr is None:
            continue
        rows[ri], rows[pr] = rows[pr], rows[ri]
        f = rows[ri][c]
        inv = Fraction(f.denominator, f.numerator)
        rows[ri] = [x * inv for x in rows[ri]]
        for k in range(r):
            if k != ri and rows[k][c] != 0:
                g = rows[k][c]
                rows[k] = [x - g * y for x, y in zip(rows[k], rows[ri])]
        pivcols.append(c)
        ri += 1
        if ri == r:
            break
    y = [ZERO] * m
    for k, c in enumerate(pivcols):
        y[c] = rows[k][m]
    return y


def find_dual(costs, matrix, rhs, primal_value, support):
    """Dual y with A^T y <= c and b.y = primal_value (solver sign convention).
    Stage 1: exact basis solve. A basis is completed from the support of the
    primal solution (slack columns preferred) and y solves B^T y = c_B; this is
    dual feasible whenever that basis is optimal. Stage 2 (fallback): the dual LP is
    solved with solve_standard_lp over a growing set J of columns (cut generation),
    y = y_plus - y_minus. Either way the result is accepted only if verify_dual
    holds, so the search procedure itself is not trusted."""
    m, n = len(matrix), len(costs)
    support = list(support)
    pure_slack = [j for j in range(n) if costs[j] == 0
                  and sum(1 for i in range(m) if matrix[i][j] != 0) == 1]
    seen = set(support)
    rest = [j for j in range(n) if j not in seen]
    orders = [support + [j for j in pure_slack if j not in seen]
              + [j for j in rest if j not in set(pure_slack)],
              support + rest]
    first = None
    for order in orders:
        cols = _independent_columns(matrix, order)
        if first is None:
            first = cols
        y = _solve_transposed(matrix, costs, cols, m)
        if verify_dual(costs, matrix, rhs, y, primal_value):
            return y
    J = sorted(set(first))
    for _ in range(80):
        k = len(J)
        nvar = 2 * m + k
        cost = [-r_ for r_ in rhs] + [r_ for r_ in rhs] + [ZERO] * k
        A, b = [], []
        for r, j in enumerate(J):
            row = ([matrix[i][j] for i in range(m)] + [-matrix[i][j] for i in range(m)]
                   + [0] * k)
            row[2 * m + r] = 1
            A.append(row)
            b.append(costs[j])
        out = solve_standard_lp(cost, A, b)
        if not out.is_ok:  # unbounded restricted LP: add more columns
            J = sorted(set(J) | set(range(min(n, k + 40))))
            continue
        ys = out.value.primal
        y = [ys[i] - ys[m + i] for i in range(m)]
        acc = [ZERO] * n
        for i, row in enumerate(matrix):
            if y[i] != 0:
                for j, a in enumerate(row):
                    if a:
                        acc[j] += a * y[i]
        viol = sorted(((acc[j] - costs[j], j) for j in range(n)
                       if acc[j] > costs[j] and j not in J), reverse=True)
        if not viol:
            if verify_dual(costs, matrix, rhs, y, primal_value):
                return y
            break
        J = sorted(set(J) | {j for _, j in viol[:40]})
    raise CertificateError("no dual certificate found")


def verify_primal(costs, matrix, rhs, primal, value) -> bool:
    return verify_standard_lp(costs, matrix, rhs,
                              LinearProgramSolution(tuple(primal), (), value, 0))


def solve_certified(costs, matrix, rhs):
    """Solve with the repository solver; verify the primal with verify_standard_lp
    and the dual with verify_dual. Returns primal, dual, value, pivots."""
    out = solve_standard_lp(costs, matrix, rhs)
    if not out.is_ok:
        raise CertificateError("LP solver refused: " + repr(out))
    sol = out.value
    if not verify_standard_lp(costs, matrix, rhs, sol):
        raise CertificateError("primal verification failed")
    support = [j for j, x in enumerate(sol.primal) if x != 0]
    y = find_dual(costs, matrix, rhs, sol.value, support)
    if not verify_dual(costs, matrix, rhs, y, sol.value):
        raise CertificateError("dual verification failed")
    return {"primal": list(sol.primal), "dual": y, "value": sol.value, "pivots": sol.pivots}


def digest(cert) -> str:
    blob = json.dumps({"primal": [fstr(x) for x in cert["primal"]],
                       "dual": [fstr(x) for x in cert["dual"]],
                       "value": fstr(cert["value"])},
                      sort_keys=True, separators=(",", ":"))
    return hashlib.sha256(blob.encode("ascii")).hexdigest()


def packing_lp(sc, t):
    cells, assigns, A = incidence(sc)
    G, C = len(assigns), len(cells)
    costs = [-1] * G + [0] * C
    matrix = [A[i] + [1 if k == i else 0 for k in range(C)] for i in range(C)]
    rhs = [t[c] for c in cells]
    return costs, matrix, rhs


def nmin_lp(sc, t):
    cells, assigns, A = incidence(sc)
    G = len(assigns)
    costs = [0] * G + [1] * G
    matrix = [row + [-a for a in row] for row in A]
    rhs = [t[c] for c in cells]
    return costs, matrix, rhs


def l1_lp(sc, t):
    """min sum |p - M q| over local q (q >= 0, sum q = 1): variables q, u, v with
    M q + u - v = p, sum q = 1, cost sum(u + v)."""
    cells, assigns, A = incidence(sc)
    G, C = len(assigns), len(cells)
    costs = [0] * G + [1] * (2 * C)
    matrix = [A[i] + [1 if k == i else 0 for k in range(C)]
              + [-1 if k == i else 0 for k in range(C)] for i in range(C)]
    matrix.append([1] * G + [0] * (2 * C))
    rhs = [t[c] for c in cells] + [ONE]
    return costs, matrix, rhs


def packing_certified(sc, t):
    """Packing LP with certificates verified on the FULL LP. As a search aid only,
    assignments that use a cell of probability 0 (their weight is forced to 0) are
    left out of the first solve; the primal is padded with zeros and the dual has
    y_i lowered to at most -1 on zero cells (b_i = 0, so the value is unchanged and
    every omitted column is satisfied because y <= 0 elsewhere). Both certificates
    are then verified against the unreduced LP."""
    costs, matrix, rhs = packing_lp(sc, t)
    cells, assigns, A = incidence(sc)
    G, C = len(assigns), len(cells)
    zero_rows = [i for i in range(C) if rhs[i] == 0]
    keep = [g for g in range(G) if not any(A[i][g] for i in zero_rows)]
    rcosts = [-1] * len(keep) + [0] * C
    rmatrix = [[A[i][g] for g in keep] + [1 if k == i else 0 for k in range(C)] for i in range(C)]
    cert = solve_certified(rcosts, rmatrix, rhs)
    primal = [ZERO] * (G + C)
    for pos, g in enumerate(keep):
        primal[g] = cert["primal"][pos]
    for k in range(C):
        primal[G + k] = cert["primal"][len(keep) + k]
    y = list(cert["dual"])
    for i in zero_rows:
        y[i] = min(y[i], Fraction(-1))
    if not verify_primal(costs, matrix, rhs, primal, cert["value"]):
        raise CertificateError("lifted primal verification failed")
    if not verify_dual(costs, matrix, rhs, y, cert["value"]):
        raise CertificateError("lifted dual verification failed")
    return {"primal": primal, "dual": y, "value": cert["value"], "pivots": cert["pivots"]}


def ms_since(t0: int) -> int:
    return (time.monotonic_ns() - t0) // 1_000_000


def summarise(name, sc, t, p_cert, n_cert, ms):
    packing = -p_cert["value"]
    cf = ONE - packing
    nmin = n_cert["value"]
    m = len(sc.contexts)
    return {
        "name": name, "contexts": m, "cells": len(t), "assignments": len(sc.assignments()),
        "packing": packing, "CF": cf, "N_min": nmin,
        "cf_le_m_minus_1_times_nmin": cf <= (m - 1) * nmin,
        "digests": {"packing_cert": digest(p_cert), "nmin_cert": digest(n_cert)},
        "ms": ms, "_certs": {"packing": p_cert, "nmin": n_cert},
    }


def analyse(name, sc, t):
    t = check_table(sc, t)
    t0 = time.monotonic_ns()
    p_cert = packing_certified(sc, t)
    n_cert = solve_certified(*nmin_lp(sc, t))
    return summarise(name, sc, t, p_cert, n_cert, ms_since(t0))


def sparse(vec):
    return {str(i): fstr(x) for i, x in enumerate(vec) if x != 0}


def parse_stored_fraction(s) -> Fraction:
    """Read "numerator/denominator" with a positive denominator; anything else is refused."""
    if type(s) is not str:
        raise CertificateError("stored certificate entry is not a string: " + repr(s))
    parts = s.split("/")
    if len(parts) != 2:
        raise CertificateError("stored certificate entry malformed: " + repr(s))
    try:
        a, b = int(parts[0]), int(parts[1])
    except ValueError as err:
        raise CertificateError("stored certificate entry malformed: " + repr(s)) from err
    if b <= 0:
        raise CertificateError("stored certificate entry malformed: " + repr(s))
    return Fraction(a, b)


def dense(sp, n):
    v = [ZERO] * n
    for k, s in sp.items():
        try:
            i = int(k)
        except (TypeError, ValueError) as err:
            raise CertificateError("stored certificate index malformed: " + repr(k)) from err
        if not 0 <= i < n:
            raise CertificateError("stored certificate index out of range: " + repr(k))
        v[i] = parse_stored_fraction(s)
    return v


def dense_list(strs):
    return [parse_stored_fraction(s) for s in strs]


def five_from_stored(stored):
    """Verify the stored certificates of the five-setting case against LPs rebuilt
    from the formulas (no solving): primal by verify_standard_lp, dual by
    verify_dual; the values are then read off the verified certificates."""
    sc, t = five_setting()
    t = check_table(sc, t)
    t0 = time.monotonic_ns()
    certs = {}
    for key, lp in (("packing", packing_lp), ("nmin", nmin_lp)):
        costs, matrix, rhs = lp(sc, t)
        try:
            e = stored[key]
            primal = dense(e["primal_nonzero"], len(costs))
            y = dense_list(e["dual"])
        except (KeyError, TypeError, AttributeError) as err:
            raise CertificateError("stored certificate block malformed: " + key) from err
        value = sum(c * x for c, x in zip(costs, primal))
        if not verify_primal(costs, matrix, rhs, primal, value):
            raise CertificateError("stored primal certificate fails: " + key)
        if not verify_dual(costs, matrix, rhs, y, value):
            raise CertificateError("stored dual certificate fails: " + key)
        certs[key] = {"primal": primal, "dual": y, "value": value, "pivots": 0}
    return summarise("five_setting", sc, t, certs["packing"], certs["nmin"], ms_since(t0))


def stored_cert_block(r):
    c = r["_certs"]
    return {k: {"primal_nonzero": sparse(c[k]["primal"]), "dual": [fstr(x) for x in c[k]["dual"]]}
            for k in ("packing", "nmin")}


def load_stored_five(path=None):
    """Stored five-setting certificates: from `path` when that file exists, otherwise
    from the committed fixture. None when no certificate block can be read."""
    source = FIXTURE if path is None else Path(path)
    if not source.exists():
        source = FIXTURE
    try:
        d = json.loads(source.read_text(encoding="utf-8"))
        return d["cases"]["five_setting"]["certificates"]
    except (OSError, KeyError, TypeError, ValueError):
        return None


# ---------------------------------------------------------------------------
# Cases
# ---------------------------------------------------------------------------

VISIBILITIES = (fr(0), fr(1, 4), fr(1, 2), fr(5, 8), fr(3, 4), fr(1))


def chsh_name(v):
    return "chsh_v=" + (fstr(v) if v.denominator != 1 else str(v.numerator))


PINNED = {
    "chsh_v=0": ("1", "0", "0"),
    "chsh_v=1/4": ("1", "0", "0"),
    "chsh_v=1/2": ("1", "0", "0"),
    "chsh_v=5/8": ("3/4", "1/4", "1/8"),
    "chsh_v=3/4": ("1/2", "1/2", "1/4"),
    "chsh_v=1": ("0", "1", "1/2"),
    "mermin_pstar": ("45/64", "19/64", "25/256"),
    "five_setting": ("227/925", "698/925", "167/925"),
    "pr_box": ("0", "1", None),
    "pr_pair": ("0", "1", None),
}


def norm(s):
    return s if "/" in s else s + "/1"


def run_cases(full=False, stored=None):
    res = {}
    for v in VISIBILITIES:
        sc, t = isotropic_chsh(v)
        res[chsh_name(v)] = analyse(chsh_name(v), sc, t)
    sc, t = mermin_family("pstar")
    res["mermin_pstar"] = analyse("mermin_pstar", sc, t)
    sc, t = mermin_family("Q")
    res["mermin_Q_5/8"] = analyse("mermin_Q_5/8", sc, t)
    sc, t = pr_boxes(1)
    res["pr_box"] = analyse("pr_box", sc, t)
    sc, t = pr_boxes(2)
    res["pr_pair"] = analyse("pr_pair", sc, t)
    if full:
        sc, t = five_setting()
        res["five_setting"] = analyse("five_setting", sc, t)
    elif stored is not None:
        res["five_setting"] = five_from_stored(stored)
    return res


def legacy_l1_measure(copies: int):
    """Reproduce contextual_fraction_is_not_general_l1_half: L1 distance (sum over
    cells) of the PR table to the uniform mixture of the 8 assignments with CHSH
    score 2 (per box; product mixture on the pair), computed cell by cell."""
    assignments = list(itertools.product((0, 1), repeat=4))

    def score(g):
        return sum(s * (1 if g[a] == g[b] else -1) for (a, b), s in zip(PR_CONTEXTS, PR_SIGNS))
    support = [g for g in assignments if score(g) == 2]
    if len(support) != 8 or any(score(g) > 2 for g in assignments):
        raise CertificateError("CHSH score 2 support is not 8 assignments")
    sc, t = pr_boxes(copies)
    total = ZERO
    for ci, o in sc.cells():
        c = ci % 4
        a, b = PR_CONTEXTS[c]
        local = Fraction(sum(1 for g in support if g[a] == o[0] and g[b] == o[1]), 8)
        total += abs(t[(ci, o)] - local)
    for box in range(copies):
        for g in assignments:
            if all(t[(4 * box + c, (g[a], g[b]))] > 0 for c, (a, b) in enumerate(PR_CONTEXTS)):
                raise CertificateError("an assignment lies in the support of a PR box")
    return total


def l1_cases():
    out = {}
    for copies, name in ((1, "pr_box"), (2, "pr_pair")):
        sc, t = pr_boxes(copies)
        t = check_table(sc, t)
        cert = solve_certified(*l1_lp(sc, t))
        out[name] = {"legacy_measure": legacy_l1_measure(copies), "exact_l1_distance": cert["value"],
                     "digest": digest(cert)}
    return out


def _refused(sc, table, fragment):
    try:
        check_table(sc, table)
    except TableError as e:
        return fragment in str(e)
    return False


def transposed_action(matrix, y, n):
    """A^T y as a list of n Fractions."""
    acc = [ZERO] * n
    for i, row in enumerate(matrix):
        if y[i] == 0:
            continue
        for j, a in enumerate(row):
            if a:
                acc[j] += a * y[i]
    return acc


def same_value_infeasible_dual(costs, matrix, rhs, y):
    """Forge a dual with the SAME value b.y as the feasible dual y that violates
    A^T y <= c in at least one column: y is moved along a direction d with b.d = 0
    until some column is violated. Returns (forged vector, violated column)."""
    m, n = len(matrix), len(costs)
    zero_rows = [i for i in range(m) if rhs[i] == 0]
    other_rows = [i for i in range(m) if rhs[i] != 0]
    directions = [{i: ONE} for i in zero_rows]
    directions += [{i: Fraction(rhs[j]), j: -Fraction(rhs[i])} for i, j in zip(other_rows, other_rows[1:])]
    base = transposed_action(matrix, y, n)
    if any(base[j] > costs[j] for j in range(n)):
        raise CertificateError("the forgery helper needs a feasible dual as input")
    for d in directions:
        dvec = [d.get(i, ZERO) for i in range(m)]
        if sum(rhs[i] * dvec[i] for i in range(m)) != 0:
            raise CertificateError("forgery direction changes the dual value")
        g = transposed_action(matrix, dvec, n)
        for j in range(n):
            if g[j] == 0:
                continue
            slack = costs[j] - base[j]
            step = (slack + 1) * Fraction(g[j].denominator, abs(g[j].numerator))
            if g[j] < 0:
                step = -step
            forged = [y[i] + step * dvec[i] for i in range(m)]
            if forged != list(y):
                return forged, j
    raise CertificateError("no value-preserving infeasible direction found")


def column_isolation_controls():
    """verify_dual on a 2 x 3 system with b = 0 (so every dual has value 0): one
    feasible dual is accepted, and three duals that each violate exactly one of
    the three columns are rejected. A check that skips any one column fails here."""
    costs = [ONE, ONE, ONE]
    matrix = [[ONE, ZERO, ONE], [ZERO, ONE, ONE]]
    rhs = [ZERO, ZERO]
    out = [("isolation system: feasible dual accepted",
            verify_dual(costs, matrix, rhs, [ONE, ZERO], ZERO))]
    for col, y in ((0, [fr(2), fr(-1)]), (1, [fr(-1), fr(2)]), (2, [ONE, ONE])):
        action = transposed_action(matrix, y, 3)
        only = [j for j in range(3) if action[j] > costs[j]] == [col]
        out.append((f"isolation system: dual violating only column {col} rejected",
                    only and not verify_dual(costs, matrix, rhs, y, ZERO)))
    return out


def negative_controls():
    """Each entry: (name, rejected-as-expected). All must be True."""
    results = []
    sc, t = isotropic_chsh(fr(5, 8))
    t = check_table(sc, t)
    cert = packing_certified(sc, t)
    costs, matrix, rhs = packing_lp(sc, t)
    results.append(("genuine dual certificate accepted",
                    verify_dual(costs, matrix, rhs, cert["dual"], cert["value"])))
    forged = list(cert["dual"])
    k = next(i for i, x in enumerate(forged) if x != 0)
    forged[k] = forged[k] + Fraction(1, 7)
    results.append(("forged dual (one entry changed) rejected",
                    not verify_dual(costs, matrix, rhs, forged, cert["value"])))
    results.append(("dual with wrong value rejected",
                    not verify_dual(costs, matrix, rhs, cert["dual"], cert["value"] + 1)))
    # The two controls above are rejected by the value test b.y == value. The next
    # ones keep the value and break only feasibility, so they are rejected by the
    # test A^T y <= c alone.
    for lp_name, lp, lp_cert in (("packing", (costs, matrix, rhs), cert),
                                 ("negative-mass", nmin_lp(sc, t), solve_certified(*nmin_lp(sc, t)))):
        lc, lm, lr = lp
        shifted, col = same_value_infeasible_dual(lc, lm, lr, lp_cert["dual"])
        same_value = sum(b * y for b, y in zip(lr, shifted)) == lp_cert["value"]
        violated = transposed_action(lm, shifted, len(lc))[col] > lc[col]
        results.append((f"{lp_name} dual with the right value but infeasible in one column rejected",
                        same_value and violated and not verify_dual(lc, lm, lr, shifted, lp_cert["value"])))
    results.extend(column_isolation_controls())
    forged_p = list(cert["primal"])
    forged_p[0] = forged_p[0] + Fraction(1, 5)
    results.append(("forged primal rejected",
                    not verify_primal(costs, matrix, rhs, forged_p, cert["value"])))
    bad = dict(t)
    bad[(0, (0, 0))] = bad[(0, (0, 0))] + Fraction(1, 16)
    bad[(0, (1, 1))] = bad[(0, (1, 1))] - Fraction(1, 16)
    results.append(("signalling table (one marginal perturbed) refused", _refused(sc, bad, "signalling")))
    bad = dict(t)
    bad[(0, (0, 0))] = bad[(0, (0, 0))] + Fraction(1, 100)
    results.append(("non-normalised table refused", _refused(sc, bad, "normalised")))
    for label, junk in (("string", "1/4"), ("bool", True)):
        bad = dict(t)
        bad[(0, (0, 0))] = junk
        results.append((f"inexact entry ({label}) refused", _refused(sc, bad, "non-exact")))
    bad = dict(t)
    delta = bad[(0, (0, 0))] + Fraction(1, 8)
    bad[(0, (0, 0))] = Fraction(-1, 8)
    bad[(0, (1, 1))] = bad[(0, (1, 1))] + delta
    results.append(("negative entry refused", _refused(sc, bad, "negative")))
    return results


# ---------------------------------------------------------------------------
# Fixture, comparison, report
# ---------------------------------------------------------------------------

def build_fixture(res, l1):
    cases = {}
    for k in sorted(res):
        r = res[k]
        cases[k] = {"packing": fstr(r["packing"]), "CF": fstr(r["CF"]), "N_min": fstr(r["N_min"]),
                    "contexts": r["contexts"], "cells": r["cells"], "assignments": r["assignments"],
                    "sha256": r["digests"]}
        if k == "five_setting":
            cases[k]["certificates"] = stored_cert_block(r)
    return {"label": LABEL,
            "note": "exact simplex over Fractions; quantum realisability not checked",
            "cases": cases,
            "l1": {k: {"legacy_measure": fstr(v["legacy_measure"]),
                       "exact_l1_distance": fstr(v["exact_l1_distance"]), "sha256": v["digest"]}
                   for k, v in sorted(l1.items())}}


def canonical(obj) -> str:
    return json.dumps(obj, sort_keys=True, indent=2) + "\n"


def collect_failures(res, l1, controls, full):
    failures = []
    for name, (pk, cf, nm) in PINNED.items():
        if name not in res:
            failures.append(f"{name}: not computed (stored certificate missing)")
            continue
        r = res[name]
        if fstr(r["packing"]) != norm(pk):
            failures.append(f"{name}: packing {fstr(r['packing'])} != {pk}")
        if fstr(r["CF"]) != norm(cf):
            failures.append(f"{name}: CF {fstr(r['CF'])} != {cf}")
        if nm is not None and fstr(r["N_min"]) != norm(nm):
            failures.append(f"{name}: N_min {fstr(r['N_min'])} != {nm}")
    for v in VISIBILITIES:
        r = res[chsh_name(v)]
        if r["CF"] != max(ZERO, 2 * v - 1) or r["N_min"] != max(ZERO, v - Fraction(1, 2)):
            failures.append(f"{chsh_name(v)}: family formula CF = max(0, 2v-1), N_min = max(0, v-1/2) differs")
    for k, r in res.items():
        if not r["cf_le_m_minus_1_times_nmin"]:
            failures.append(f"{k}: CF <= (m-1) N_min fails")
    ps, q = res["mermin_pstar"], res["chsh_v=5/8"]
    if not ps["CF"] > 2 * ps["N_min"]:
        failures.append("pstar: CF > 2 N_min fails")
    if not (q["CF"] < ps["CF"] and q["N_min"] > ps["N_min"]):
        failures.append("order reversal pstar vs Q_{5/8} fails")
    if "five_setting" in res:
        f = res["five_setting"]
        if not f["CF"] > 4 * f["N_min"]:
            failures.append("five_setting: CF > 4 N_min fails")
    for name, d in (("pr_box", 2), ("pr_pair", 4)):
        if l1[name]["legacy_measure"] != d or l1[name]["exact_l1_distance"] != d:
            failures.append(f"{name}: L1 distance is not {d}")
    for name, ok in controls:
        if not ok:
            failures.append("negative control failed: " + name)
    return failures


def fmt_ms(ms):
    return f"{ms // 1000}.{ms % 1000:03d}"


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--write-fixture", action="store_true",
                    help="(re)write the fixture JSON; the five-setting entry is carried over "
                         "from the committed fixture after exact verification unless --full")
    ap.add_argument("--full", action="store_true",
                    help="also solve the five-setting LPs from scratch (a few minutes)")
    ap.add_argument("--fixture", default=str(FIXTURE), help="fixture path to write or compare")
    args = ap.parse_args(argv)
    t0 = time.monotonic_ns()
    stored = load_stored_five(args.fixture)
    failures = []
    try:
        res = run_cases(full=args.full, stored=stored)
        if args.full and stored is not None and res["five_setting"]["_certs"] is not None:
            if stored_cert_block(res["five_setting"]) != stored:
                failures.append("freshly solved five-setting certificates differ from the stored ones")
        l1 = l1_cases()
        controls = negative_controls()
    except (TableError, CertificateError) as e:
        print("FAIL: " + repr(e))
        return 1
    failures += collect_failures(res, l1, controls, args.full)
    print(f"{LABEL}: exact CF and N_min by simplex over Fractions; quantum realisability NOT checked")
    print(f"{'case':<14}{'m':>3}{'cells':>6}{'assign':>7}{'packing':>11}{'CF':>10}{'N_min':>10}"
          f"  CF>2N CF>4N  seconds")
    for k in sorted(res):
        r = res[k]
        print(f"{k:<14}{r['contexts']:>3}{r['cells']:>6}{r['assignments']:>7}{fstr(r['packing']):>11}"
              f"{fstr(r['CF']):>10}{fstr(r['N_min']):>10}  {str(r['CF'] > 2 * r['N_min']):<5} "
              f"{str(r['CF'] > 4 * r['N_min']):<5}  {fmt_ms(r['ms'])}"
              + ("  (stored certificates re-verified)" if k == "five_setting" and not args.full else ""))
    for k, v in sorted(l1.items()):
        print(f"{LABEL}: {k}: CHSH-L1 distance, legacy measure {fstr(v['legacy_measure'])}, "
              f"exact LP minimum {fstr(v['exact_l1_distance'])}; CF {fstr(res[k]['CF'])}")
    print(f"{LABEL}: CF is not half of the L1 defect in general (pair: L1 4, CF 1)")
    ps, q = res["mermin_pstar"], res["chsh_v=5/8"]
    print(f"{LABEL}: order reversal: p* CF {fstr(ps['CF'])} > 2 N_min {fstr(2 * ps['N_min'])}; "
          f"Q_5/8 has smaller CF {fstr(q['CF'])} and larger N_min {fstr(q['N_min'])}")
    print(f"{LABEL}: negative controls rejected as expected: "
          f"{sum(1 for _, ok in controls if ok)} of {len(controls)}")
    path = Path(args.fixture)
    if "five_setting" in res:
        text = canonical(build_fixture(res, l1))
        if args.write_fixture:
            if failures:
                print("refusing to write fixture: " + "; ".join(failures))
                return 1
            path.write_text(text, encoding="utf-8", newline="\n")
            print(f"wrote {path}")
        elif path.exists():
            if path.read_text(encoding="utf-8") != text:
                failures.append("fixture differs from fresh computation")
        else:
            failures.append("fixture missing (run with --write-fixture)")
    else:
        failures.append("five-setting stored certificates missing: run --write-fixture --full once")
    print(f"total seconds {fmt_ms(ms_since(t0))}")
    if failures:
        print("FAIL: " + "; ".join(failures))
        return 1
    print("PASS")
    return 0


if __name__ == "__main__":
    sys.exit(main())
