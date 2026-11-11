#!/usr/bin/env python3
"""Exact certificate checks for Gamma reconciliation, residual splitting, the closure premium and
the repair-policy refutation. Every figure is FINITE_COMPUTATION over the rationals.

Sources (read-only references, reconstructed from the stated claims; nothing is copied and no
legacy data file is loaded):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/rust/src/functional/gamma_reconciliation.rs,
  code/rust/src/functional/residual_splitting.rs, code/rust/src/wdp/solver_of_solvers.rs.
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120: code/rust/core_functional/src/gamma_reconciliation.rs,
  code/rust/core_functional/src/residual_splitting.rs,
  code/rust/core_solvers/src/solver_cohomology_splitting.rs, code/rust/core_wdp/src/solver_of_solvers.rs,
  code/rust/tests/core_wdp/derivation_controls/wdp_repair_policy.rs.
The Lean statements are in lean4/WitnessedDifference/GammaReconciliation.lean.

1. Gamma reconciliation. Data D (m x n), A (m x k), weights w > 0. Gamma_raw(x) = ||D x||_{1,w},
Gamma_quot(x) = min_u ||D x + A u||_{1,w}. Checked: a dual certificate of one quotient value; a
complete vertex table (all 2^m sign vectors, m <= MAX_VERTEX_ROWS = 16, a resource fence of the
checker); a Farkas certificate for one vertex, replayed to an explicit value gap; a value gap; a
zero-test gap; raw descent D d0 = 0 and quotient descent D d0 = A G. Gamma_quot is also computed
exactly by `phi1` of scripts/check_cycle_balance_phi1.py (weights folded into the rows), so a complete
table is cross-checked against raw = quot on a grid of x. Not checked: the converse of the vertex
criterion (that every failed vertex has a Farkas certificate) for general data.

2. Residual splitting. A certificate (d0, B, N, S^-1, H, C, L, E, F) is replayed:
S S^-1 = S^-1 S = I, B = d0 F, d0 = B E, C = B (U + H Q), L = (N - B H) Q, C + L = I, C C = C,
L d0 = 0, and the weighted operator norm max_j sum_i w_i |L_ij| / w_j is returned (L = (N - B H) Q
follows from C + L = I, C = B (U + H Q) and S S^-1 = I, so it is not a separate check). The sandwich
Phi1(x) <= ||L x|| <= ||L|| Phi1(x) is replayed with Phi1 from `phi1`; `sandwich_bounds` checks the two
inequalities on given data, and the countermodel d0 = 0, C = 1, L = 0 (C + L = I, C C = C, L d0 = 0)
is refused on the left inequality. The 13-row system of the
contractive-complement question for span(1,1,1) is checked as a Farkas certificate (y >= 0,
y^T M = 0, y^T b < 0) at tau = 1 and tau = 1333/1000; at tau = 4/3 the same multipliers fail and the
uniform splitting attains 4/3.

3. Closure premium. On a declared 2-complex (edges with positive integer weights, triangular faces),
v* = min ||omega - [d0 | d2] g||_{1,w} and v_closed = the same minimum over residuals r with d1 r = 0.
Both are computed with `phi1` and then certified independently: v* by (g, Y) with |Y| <= w,
[d0|d2]^T Y = 0 and Y . omega = value; v_closed by (g, Y, lam) with r closed, |Y| <= w and
Z = Y - d1^T lam annihilating [d0|d2], Z . omega = value (for every closed r' = omega - B g',
||r'|| >= Y . r' = Z . omega). Labels: ExactRepair (v* = 0), ClosedResidual (v_closed = v*),
ActiveClosureFailure (v_closed > v*); these compare values and are not the classifier labels of
scripts/check_l1_cochain_classifier.py (closure predicate d1 omega = 0).

4. Repair policy. One-cell window and filled triangle with h_n = 2^-n: exact values up to index 40,
the strict-decrease gate, the refused coboundary edit, R_cl undefined at 0. Phi1 on the triangle is
certified by a dual y (|y| <= 1, y annihilates d0, y . x = residual norm). No uniform decrement, for
every epsilon: for each exact epsilon = p/q > 0 the step n = max(0, bits(q) - bits(p)), computed from
epsilon, is accepted by the gate with drop 2^-(n+1) < epsilon (p 2^(n+1) >= 2^bits(q) > q), so every
candidate epsilon is refused; there is no step window.

Known limit: the projections reuse the active-set enumeration of `phi1` (cap 100000 active sets), so
the source's 30-edge carrier (v* = 15/2, premium 3/2) is refused, not checked.

TASK, CLASS, COST for each minimum: Gamma_quot(x): all rational u, cost ||D x + A u||_{1,w}; Phi1(x):
all rational potentials, cost ||x - d0 a||_{1,w}; v* and v_closed: all rational gauges (closed
residuals for v_closed), weighted l1 cost. Floats and bools are refused throughout.

Usage: python3 scripts/check_gamma_reconciliation.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_PHI1_PATH = ROOT / "scripts/check_cycle_balance_phi1.py"
_spec = importlib.util.spec_from_file_location("check_cycle_balance_phi1", _PHI1_PATH)
_cb = sys.modules.get("check_cycle_balance_phi1")
if _cb is None:
    _cb = importlib.util.module_from_spec(_spec)
    sys.modules["check_cycle_balance_phi1"] = _cb
    _spec.loader.exec_module(_cb)
phi1, solve_exact, rank_exact, Refusal = _cb.phi1, _cb.solve_exact, _cb.rank_exact, _cb.Refusal

MAX_VERTEX_ROWS = 16
Q = Fraction


# ---------------------------------------------------------------- exact data
def _q(x, where):
    if type(x) is int or type(x) is Fraction:
        return Fraction(x)
    raise Refusal(f"{where}: entry {x!r} is not an exact rational")


def _vec(v, n, where):
    if not isinstance(v, (list, tuple)) or len(v) != n:
        raise Refusal(f"{where}: expected {n} entries")
    return [_q(x, where) for x in v]


def _mat(M, rows, cols, where):
    if not isinstance(M, (list, tuple)) or len(M) != rows:
        raise Refusal(f"{where}: expected {rows} rows")
    return [_vec(r, cols, where) for r in M]


def _apply(M, v):
    return [sum((a * b for a, b in zip(row, v)), Fraction(0)) for row in M]


def _apply_t(M, z, cols):
    return [sum((M[i][j] * z[i] for i in range(len(M))), Fraction(0)) for j in range(cols)]


def _dot(a, b):
    return sum((x * y for x, y in zip(a, b)), Fraction(0))


def _mul(A, B, s):
    return [[sum((row[t] * B[t][j] for t in range(len(B))), Fraction(0)) for j in range(s)] for row in A]


def _ident(m):
    return [[Fraction(int(i == j)) for j in range(m)] for i in range(m)]


def _wnorm(w, v):
    return sum((wi * abs(x) for wi, x in zip(w, v)), Fraction(0))


def weighted_projection(M, w, target, solver=None):
    """min_g ||target - M g||_{1,w} through `phi1` (weights folded into the rows); certified. `solver`
    replaces `phi1` only in the negative control of the certification guard."""
    solver = phi1 if solver is None else solver
    m = len(target)
    if not M or not M[0]:
        return {"value": _wnorm(w, target), "g": [], "y": [w[i] * ((x > 0) - (x < 0)) for i, x in enumerate(target)]}
    rows = [[w[i] * M[i][j] for j in range(len(M[0]))] for i in range(m)]
    r = solver(rows, [w[i] * target[i] for i in range(m)])
    if r["status"] != "CERTIFIED":
        raise Refusal("projection value has no zero-gap dual")
    return {"value": r["value"], "g": r["a"], "y": [w[i] * r["y"][i] for i in range(m)]}


# ---------------------------------------------------------------- 1. Gamma reconciliation
def all_sign_vectors(m):
    if m > MAX_VERTEX_ROWS:
        raise Refusal(f"{m} rows exceed the vertex-table limit {MAX_VERTEX_ROWS}")
    return [tuple(s) for s in product((-1, 1), repeat=m)]


class RepairQuotientProblem:
    def __init__(self, n, k, D, A, w):
        self.m, self.n, self.k = len(w), n, k
        self.w = _vec(w, len(w), "weights")
        if any(x <= 0 for x in self.w):
            raise Refusal("a weight is not strictly positive")
        self.D = _mat(D, self.m, n, "D")
        self.A = _mat(A, self.m, k, "A")

    def raw(self, x):
        return _wnorm(self.w, _apply(self.D, _vec(x, self.n, "x")))

    def residual(self, x, u):
        dx = _apply(self.D, _vec(x, self.n, "x"))
        au = _apply(self.A, _vec(u, self.k, "u"))
        return [p + q for p, q in zip(dx, au)]

    def residual_norm(self, x, u):
        return _wnorm(self.w, self.residual(x, u))

    def quotient(self, x):
        """Gamma_quot(x) exactly (min over u of ||D x + A u||), with its zero-gap dual."""
        dx = _apply(self.D, _vec(x, self.n, "x"))
        neg = [[-a for a in row] for row in self.A]
        return weighted_projection(neg, self.w, dx)

    def _check_dual(self, z):
        z = _vec(z, self.m, "dual")
        if any(abs(zi) > wi for zi, wi in zip(z, self.w)):
            raise Refusal("dual outside the weight box")
        if any(v != 0 for v in _apply_t(self.A, z, self.k)):
            raise Refusal("dual does not annihilate A")
        return z

    def verify_quotient_certificate(self, x, u, residual, dual, value):
        if self.residual(x, u) != _vec(residual, self.m, "residual"):
            raise Refusal("residual differs from D x + A u")
        if _wnorm(self.w, residual) != _q(value, "value"):
            raise Refusal("value differs from the weighted norm of the residual")
        z = self._check_dual(dual)
        if _dot(z, _apply(self.D, _vec(x, self.n, "x"))) != value:
            raise Refusal("dual pairing with D x differs from the value")
        return Fraction(value)

    def target(self, sign):
        if len(sign) != self.m or any(type(s) is not int or s not in (1, -1) for s in sign):
            raise Refusal(f"{sign!r} is not a sign vector of length {self.m}")
        return _apply_t(self.D, [wi if s == 1 else -wi for wi, s in zip(self.w, sign)], self.n)

    def verify_vertex_extension(self, sign, z):
        t = self.target(sign)
        z = _vec(z, self.m, "extension")
        if any(abs(zi) > wi for zi, wi in zip(z, self.w)):
            raise Refusal(f"extension for {sign} leaves the weight box")
        if any(v != 0 for v in _apply_t(self.A, z, self.k)):
            raise Refusal(f"extension for {sign} does not annihilate A")
        if _apply_t(self.D, z, self.n) != t:
            raise Refusal(f"extension for {sign} misses the restriction to D")

    def verify_vertex_table(self, entries):
        table = {}
        for sign, z in entries:
            key = tuple(sign)
            if key in table:
                raise Refusal(f"vertex table repeats {key}")
            table[key] = z
        signs = all_sign_vectors(self.m)
        for s in signs:
            if s not in table:
                raise Refusal(f"vertex table has no entry for {s}")
            self.verify_vertex_extension(s, table[s])
        if len(table) != len(signs):
            raise Refusal("vertex table has a stray sign vector")

    def verify_vertex_farkas(self, sign, upper, lower, annihilator, restriction):
        t = self.target(sign)
        up = _vec(upper, self.m, "upper")
        lo = _vec(lower, self.m, "lower")
        lam = _vec(annihilator, self.k, "annihilator")
        mu = _vec(restriction, self.n, "restriction")
        if any(v < 0 for v in up + lo):
            raise Refusal("a Farkas multiplier is negative")
        al, dm = _apply(self.A, lam), _apply(self.D, mu)
        if any(up[i] - lo[i] + al[i] + dm[i] != 0 for i in range(self.m)):
            raise Refusal("Farkas combination is nonzero")
        cap = sum((self.w[i] * (up[i] + lo[i]) for i in range(self.m)), Fraction(0))
        if not cap + _dot(mu, t) < 0:
            raise Refusal("Farkas bound is not negative")
        x, u = [-v for v in mu], [-v for v in lam]
        return x, u, self.verify_value_gap(x, u)

    def verify_value_gap(self, x, u):
        raw, bound = self.raw(x), self.residual_norm(x, u)
        if not bound < raw:
            raise Refusal("residual norm is not below Gamma_raw(x)")
        return raw, bound

    def verify_zero_test_gap(self, x, u):
        dx = _apply(self.D, _vec(x, self.n, "x"))
        if all(v == 0 for v in dx) or any(v != 0 for v in self.residual(x, u)):
            raise Refusal("pair does not separate the zero tests")
        return self.raw(x)

    def verify_raw_descent(self, d0, c):
        d0 = _mat(d0, self.n, c, "d0")
        if any(v != 0 for row in _mul(self.D, d0, c) for v in row):
            raise Refusal("D d0 is nonzero")

    def verify_quotient_descent(self, d0, G, c):
        d0 = _mat(d0, self.n, c, "d0")
        G = _mat(G, self.k, c, "G")
        if _mul(self.D, d0, c) != _mul(self.A, G, c):
            raise Refusal("D d0 differs from A G")


def col(v):
    return [[x] for x in v]


def duplicated(w=(1, 1)):
    return RepairQuotientProblem(1, 1, col([1, 1]), col([1, 0]), list(w))


def opposite():
    return RepairQuotientProblem(1, 1, col([1, 1]), col([1, -1]), [1, 1])


OPP_TABLE = [((-1, -1), [-1, -1]), ((-1, 1), [0, 0]), ((1, -1), [0, 0]), ((1, 1), [1, 1])]
DUP_FARKAS = dict(sign=(1, 1), upper=[0, 1], lower=[0, 0], annihilator=[1], restriction=[-1])


# ---------------------------------------------------------------- 2. residual splitting
def weighted_l1_operator_norm(M, w):
    m = len(w)
    w = _vec(w, m, "weights")
    if any(x <= 0 for x in w):
        raise Refusal("a weight is not strictly positive")
    M = _mat(M, m, m, "operator")
    best = Fraction(0)
    for j in range(m):
        best = max(best, sum((w[i] * abs(M[i][j]) for i in range(m)), Fraction(0)) / w[j])
    return best


def splitting_from_parameter(B, N, Sinv, H):
    m, r = len(B), (len(B[0]) if B else 0)
    s = m - r
    U, Qr = Sinv[:r], Sinv[r:]
    HQ = _mul(H, Qr, m) if r else []
    C = _mul(B, [[a + b for a, b in zip(U[i], HQ[i])] for i in range(r)], m) if r else \
        [[Fraction(0)] * m for _ in range(m)]
    BH = _mul(B, H, s) if r else [[Fraction(0)] * s for _ in range(m)]
    NB = [[N[i][j] - BH[i][j] for j in range(s)] for i in range(m)]
    L = _mul(NB, Qr, m) if s else [[Fraction(0)] * m for _ in range(m)]
    return C, L


def verify_splitting(cert, w):
    """Replays every identity of the splitting certificate; returns ||L||_{1,w}."""
    m, k = len(w), cert["k"]
    r = len(cert["B"][0]) if cert["B"] and cert["B"][0] else 0
    s = m - r
    d0 = _mat(cert["d0"], m, k, "d0")
    B = _mat(cert["B"], m, r, "B")
    N = _mat(cert["N"], m, s, "N")
    Sinv = _mat(cert["Sinv"], m, m, "S^-1")
    H = _mat(cert["H"], r, s, "H")
    E = _mat(cert["E"], r, k, "E")
    F = _mat(cert["F"], k, r, "F")
    C = _mat(cert["C"], m, m, "C")
    L = _mat(cert["L"], m, m, "L")
    S = [B[i] + N[i] for i in range(m)]
    I = _ident(m)
    if _mul(S, Sinv, m) != I or _mul(Sinv, S, m) != I:
        raise Refusal("S S^-1 = I fails")
    if r and B != _mul(d0, F, r):
        raise Refusal("B = d0 F fails")
    if k and d0 != (_mul(B, E, k) if r else [[Fraction(0)] * k for _ in range(m)]):
        raise Refusal("d0 = B E fails")
    if [[C[i][j] + L[i][j] for j in range(m)] for i in range(m)] != I:
        raise Refusal("C + L = I fails")
    if _mul(C, C, m) != C:
        raise Refusal("C C = C fails")
    if k and any(v != 0 for row in _mul(L, d0, k) for v in row):
        raise Refusal("L d0 = 0 fails")
    # With S S^-1 = I, B (U + H Q) + (N - B H) Q = B U + N Q = I, so C = B (U + H Q) and C + L = I
    # give L = (N - B H) Q.
    if C != splitting_from_parameter(B, N, Sinv, H)[0]:
        raise Refusal("C = B (U + H Q) fails")
    return weighted_l1_operator_norm(L, w)


def verify_transport(T, C, Cp):
    m = len(T)
    T, C, Cp = _mat(T, m, m, "T"), _mat(C, m, m, "C"), _mat(Cp, m, m, "C'")
    if _mul(T, C, m) != _mul(Cp, T, m):
        raise Refusal("T C = C' T fails")


def make_cert(d0, k, B, N, Sinv, H, E, F):
    B, N, Sinv, H = ([[Fraction(x) for x in r] for r in M] for M in (B, N, Sinv, H))
    C, L = splitting_from_parameter(B, N, Sinv, H)
    return {"d0": d0, "k": k, "B": B, "N": N, "Sinv": Sinv, "H": H, "C": C, "L": L, "E": E, "F": F}


def line2(h):
    return make_cert([[1], [1]], 1, [[1], [1]], [[0], [1]], [[1, 0], [-1, 1]], [[h]], [[1]], [[1]])


def line3_uniform():
    third = Fraction(1, 3)
    return make_cert([[1], [1], [1]], 1, [[1], [1], [1]], [[0, 0], [1, 0], [0, 1]],
                     [[1, 0, 0], [-1, 1, 0], [-1, 0, 1]], [[third, third]], [[1]], [[1]])


def sandwich_bounds(d0, L, w, x, norm):
    """Phi1(x) <= ||L x||_{1,w} <= norm Phi1(x) on given data, with Phi1 from `phi1`."""
    m = len(w)
    w = _vec(w, m, "weights")
    x = _vec(x, m, "x")
    p = weighted_projection([[Fraction(v) for v in r] for r in d0], w, x)["value"]
    lx = _wnorm(w, _apply(_mat(L, m, m, "L"), x))
    if not p <= lx:
        raise Refusal("sandwich left inequality Phi1(x) <= ||L x|| fails")
    if not lx <= norm * p:
        raise Refusal("sandwich right inequality ||L x|| <= ||L|| Phi1(x) fails")
    return p, lx


def sandwich(cert, w, x):
    """Phi1(x) <= ||L x||_{1,w} <= ||L|| Phi1(x) for a replayed splitting certificate."""
    norm = verify_splitting(cert, w)
    p, lx = sandwich_bounds(cert["d0"], cert["L"], w, x, norm)
    return p, lx, norm


def thirteen_rows(tau):
    """The 13-row system (unknowns a_0..a_2, then t_ij at 3 + 3 i + j) at s = 1, bound tau."""
    n, rows = 12, []

    def row(entries, rhs):
        v = [Fraction(0)] * n
        for idx, c in entries:
            v[idx] += c
        rows.append((v, Fraction(rhs)))
    for j in range(3):
        row([(j, -1), (3 + 4 * j, -1)], -1)
        for i in range(3):
            if i != j:
                row([(j, 1), (3 + 3 * i + j, -1)], 0)
        row([(3 + 3 * i + j, 1) for i in range(3)], tau)
    row([(0, -1), (1, -1), (2, -1)], -1)
    return rows


def verify_farkas(rows, y):
    if len(y) != len(rows):
        raise Refusal("multiplier count differs from row count")
    y = [_q(v, "multiplier") for v in y]
    if any(v < 0 for v in y):
        raise Refusal("a multiplier is negative")
    n = len(rows[0][0])
    if any(sum((y[r] * rows[r][0][c] for r in range(len(rows))), Fraction(0)) != 0 for c in range(n)):
        raise Refusal("multiplier combination is nonzero")
    b = sum((y[r] * rows[r][1] for r in range(len(rows))), Fraction(0))
    if not b < 0:
        raise Refusal("combined right-hand side is not negative")
    return b


# ---------------------------------------------------------------- 3. closure premium
def carrier(num_vertices, edges, faces):
    seen = set()
    for t, h, wt in edges:
        if not (0 <= t < num_vertices and 0 <= h < num_vertices):
            raise Refusal("edge endpoint outside the carrier")
        if t == h:
            raise Refusal("self-loop")
        if type(wt) is not int or wt <= 0:
            raise Refusal("edge weight is not a positive int")
        key = (min(t, h), max(t, h))
        if key in seen:
            raise Refusal("parallel or reversed duplicate edge")
        seen.add(key)
    fseen = set()
    d1 = []
    for f in faces:
        if len(set(f)) != 3 or any(not 0 <= v < num_vertices for v in f):
            raise Refusal("degenerate face or face vertex outside the carrier")
        key = tuple(sorted(f))
        if key in fseen:
            raise Refusal("duplicate face")
        fseen.add(key)
        rowf = [Fraction(0)] * len(edges)
        u, v, x = f
        for a, b in ((u, v), (v, x), (x, u)):
            for e, (t, h, _) in enumerate(edges):
                if (t, h) == (a, b):
                    rowf[e] += 1
                    break
                if (t, h) == (b, a):
                    rowf[e] -= 1
                    break
            else:
                raise Refusal("face side is not a declared edge")
        d1.append(rowf)
    d0 = [[Fraction((j == h) - (j == t)) for j in range(num_vertices)] for t, h, _ in edges]
    B = [d0[e] + [d1[f][e] for f in range(len(d1))] for e in range(len(edges))]
    w = [Fraction(wt) for _, _, wt in edges]
    return {"V": num_vertices, "d0": d0, "d1": d1, "B": B, "w": w, "m": len(edges)}


def _kernel(M, n):
    """A basis of {k : M k = 0} over Q (M has n columns)."""
    if not M:
        return [[Fraction(int(i == j)) for i in range(n)] for j in range(n)]
    R = [[Fraction(x) for x in r] for r in M]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(R)) if R[i][c] != 0), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        R[r] = [x / R[r][c] for x in R[r]]
        for i in range(len(R)):
            if i != r and R[i][c] != 0:
                f = R[i][c]
                R[i] = [x - f * y for x, y in zip(R[i], R[r])]
        piv.append(c)
        r += 1
    basis = []
    for fcol in (c for c in range(n) if c not in piv):
        v = [Fraction(0)] * n
        v[fcol] = Fraction(1)
        for i, pc in enumerate(piv):
            v[pc] = -R[i][fcol]
        basis.append(v)
    return basis


def verify_span_certificate(K, omega, g, Y, value):
    B, w, m = K["B"], K["w"], K["m"]
    r = [omega[e] - _dot(B[e], g) for e in range(m)]
    if _wnorm(w, r) != value:
        raise Refusal("span certificate: value differs from the residual norm")
    if any(abs(Y[e]) > w[e] for e in range(m)):
        raise Refusal("span certificate: dual outside the weight box")
    if any(v != 0 for v in _apply_t(B, Y, len(B[0]))):
        raise Refusal("span certificate: dual does not annihilate [d0 | d2]")
    if _dot(Y, omega) != value:
        raise Refusal("span certificate: dual value differs")


def verify_closed_certificate(K, omega, g, Y, lam, value):
    B, d1, w, m = K["B"], K["d1"], K["w"], K["m"]
    r = [omega[e] - _dot(B[e], g) for e in range(m)]
    if any(_dot(f, r) != 0 for f in d1):
        raise Refusal("closed certificate: residual is not closed")
    if _wnorm(w, r) != value:
        raise Refusal("closed certificate: value differs from the residual norm")
    if any(abs(Y[e]) > w[e] for e in range(m)):
        raise Refusal("closed certificate: dual outside the weight box")
    Z = [Y[e] - sum((lam[f] * d1[f][e] for f in range(len(d1))), Fraction(0)) for e in range(m)]
    if any(v != 0 for v in _apply_t(B, Z, len(B[0]))):
        raise Refusal("closed certificate: Y - d1^T lam does not annihilate [d0 | d2]")
    if _dot(Z, omega) != value:
        raise Refusal("closed certificate: dual value differs")


def solve_window(K, omega):
    omega = _vec(omega, K["m"], "omega")
    B, d1, w, m = K["B"], K["d1"], K["w"], K["m"]
    cols = len(B[0])
    gauge = weighted_projection(K["d0"], w, omega)["value"]
    span = weighted_projection(B, w, omega)
    verify_span_certificate(K, omega, span["g"], span["y"], span["value"])
    rank_b = rank_exact(B)
    b1 = m - rank_exact(K["d0"]) - (rank_exact(d1) if d1 else 0)
    out = {"phi1": gauge, "v_star": span["value"], "b1": b1, "rank": rank_b}
    if not d1:
        out.update(v_closed=span["value"], premium=Fraction(0))
    else:
        d1B = [[_dot(f, [B[e][c] for e in range(m)]) for c in range(cols)] for f in d1]
        g0 = solve_exact(d1B, [_dot(f, omega) for f in d1])
        if g0 is None:
            # d1 B = [0 | d1 d1^T] and d1 omega lies in the image of the Gram matrix d1 d1^T, so the
            # system is always consistent; reaching this line is a defect of the checker.
            raise RuntimeError("internal: closed system (d1 B) g = d1 omega is inconsistent")
        y0 = _apply(B, g0)
        shifted = [omega[e] - y0[e] for e in range(m)]
        ker = _kernel(d1B, cols)
        V = [[_dot(B[e], kv) for kv in ker] for e in range(m)]
        cl = weighted_projection(V, w, shifted)
        g = [g0[c] + sum((cl["g"][j] * ker[j][c] for j in range(len(ker))), Fraction(0)) for c in range(cols)]
        BtY = _apply_t(B, cl["y"], cols)
        lam = solve_exact([[d1B[f][c] for f in range(len(d1))] for c in range(cols)], BtY)
        if lam is None:
            # The closed dual annihilates B ker(d1 B), so B^T y lies in the row space of d1 B;
            # reaching this line is a defect of the checker.
            raise RuntimeError("internal: no multiplier for the closed dual")
        verify_closed_certificate(K, omega, g, cl["y"], lam, cl["value"])
        out.update(v_closed=cl["value"], premium=cl["value"] - span["value"], closed_g=g,
                   closed_y=cl["y"], closed_lam=lam)
    out["span_g"], out["span_y"] = span["g"], span["y"]
    if out["v_star"] == 0:
        out["status"] = "ExactRepair"
    elif out["v_closed"] == out["v_star"]:
        out["status"] = "ClosedResidual"
    else:
        out["status"] = "ActiveClosureFailure"
    out["curl"] = [_dot(f, omega) for f in d1]
    return out


def unit(pairs):
    return [(t, h, 1) for t, h in pairs]


PREMIUM = (4, [(0, 1, 1), (1, 2, 1), (2, 0, 1), (0, 3, 5), (3, 1, 5)], [(0, 1, 2)])
PREMIUM_OMEGA = [-1, 0, 0, 1, 1]
REVIEW = (5, unit([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (2, 3), (2, 4), (3, 4)]), [(0, 1, 2), (2, 3, 4)])
REVIEW_OMEGA = [0, 1, 3, 2, 0, -2, -1, 3]
BOWTIE_FILLED = (5, unit([(0, 1), (1, 2), (2, 0), (0, 3), (3, 4), (4, 0)]), [(0, 1, 2)])
FILLED_TRIANGLE = (3, unit([(0, 1), (1, 2), (2, 0)]), [(0, 1, 2)])


def wheel13():
    edges = [(0, s) for s in range(1, 7)] + [(r, 1 if r == 6 else r + 1) for r in range(1, 7)] + [(1, 4)]
    omega = [0] * 13
    for e in range(6, 12):
        omega[e] = 1
    return (7, unit(edges), [(0, 1, 2)]), omega


# ---------------------------------------------------------------- 4. repair policy
def one_cell(n):
    if not 0 <= n <= 40:
        raise Refusal("index outside the checked window 0..40")
    h = Fraction(1, 2 ** n)
    return {"phi": abs(h), "gamma": abs(h), "r_cl": Fraction(1)}


def tri_d0(f):
    return [f[1] - f[0], f[2] - f[1], f[2] - f[0]]


def tri_curl(x):
    return x[0] + x[1] - x[2]


def verify_tri_phi(x, f, y):
    """Certifies min_f' ||x - d0 f'||_1 = ||x - d0 f||_1 on the filled triangle: |y_i| <= 1,
    y . d0 f' = 0 for every f' (y annihilates d0), and y . x = ||x - d0 f||_1."""
    x, f, y = _vec(x, 3, "x"), _vec(f, 3, "repair"), _vec(y, 3, "dual")
    if any(abs(v) > 1 for v in y):
        raise Refusal("triangle Phi1 certificate: dual outside the unit box")
    if [-y[0] - y[2], y[0] - y[1], y[1] + y[2]] != [0, 0, 0]:
        raise Refusal("triangle Phi1 certificate: dual does not annihilate d0")
    value = sum((abs(a - b) for a, b in zip(x, tri_d0(f))), Fraction(0))
    if _dot(y, x) != value:
        raise Refusal("triangle Phi1 certificate: dual value differs from the residual norm")
    return value


def tri_phi(x):
    """Phi1 on the filled triangle with gauge repairs: |d1 x|, certified by the repair
    f = (0, x01, x01 + x12) and the dual y = sign(d1 x) (1, 1, -1)."""
    x = [Fraction(v) for v in x]
    sg = 1 if tri_curl(x) >= 0 else -1
    return verify_tri_phi(x, [Fraction(0), x[0], x[0] + x[1]], [sg, sg, -sg])


def tri_state(n):
    if not 0 <= n <= 40:
        raise Refusal("index outside the checked window 0..40")
    s = Fraction(1, 2 ** n)
    phi = tri_phi([s, s, 0])
    gamma = abs(tri_curl([s, s, 0]))
    return {"phi": phi, "gamma": gamma, "r_cl": gamma / phi}


def gate(cur, nxt):
    return nxt["phi"] < cur["phi"]


def r_cl(phi, gamma):
    if phi == 0:
        raise Refusal("R_cl is undefined when Phi1 = 0")
    return Fraction(gamma) / Fraction(phi)


def one_cell_phi(n):
    """Phi1(h_n) = 2^-n on the one-cell window, exact for every index n >= 0."""
    if type(n) is not int or n < 0:
        raise Refusal("index is not a nonnegative int")
    return Fraction(1, 2 ** n)


def uniform_decrement(eps):
    """Refuses every candidate uniform drop epsilon = p/q > 0: the step n = max(0, bits(q) - bits(p))
    is accepted by the gate and drops by 2^-(n+1) < eps, since p 2^(n+1) >= 2^(bits(p) + n) >= 2^bits(q) > q."""
    eps = _q(eps, "epsilon")
    if eps <= 0:
        raise Refusal("a nonpositive epsilon is not a uniform drop")
    n = max(0, eps.denominator.bit_length() - eps.numerator.bit_length())
    a, b = one_cell_phi(n), one_cell_phi(n + 1)
    drop = a - b
    if b < a and drop < eps:
        raise Refusal(f"no uniform decrement: drop 2^-{n + 1} < {eps} at accepted step {n}")
    raise RuntimeError("internal: the chosen step does not undercut epsilon")


# ---------------------------------------------------------------- cases
def _valid_cases():
    def dup_two_vs_one():
        p = duplicated()
        assert p.raw([1]) == 2
        v = p.verify_quotient_certificate([1], [-1], [0, 1], [0, 1], 1)
        assert v == 1 and p.quotient([1])["value"] == 1
        return "raw 2, quot 1, dual (0, 1)"

    def dup_weighted():
        p = duplicated((2, 3))
        assert p.raw([1]) == 5
        assert p.verify_quotient_certificate([1], [-1], [0, 1], [0, 3], 3) == 3
        assert p.quotient([1])["value"] == 3
        return "weights (2, 3): raw 5, quot 3, dual (0, 3)"

    def dup_farkas():
        x, u, gap = duplicated().verify_vertex_farkas(**DUP_FARKAS)
        assert (x, u, gap) == ([1], [-1], (2, 1)), (x, u, gap)
        return "vertex (1, 1) Farkas certificate gives x = 1, u = -1, raw 2 > 1"

    def opp_table():
        p = opposite()
        p.verify_vertex_table(OPP_TABLE)
        grid = [Fraction(a, 2) for a in range(-6, 7)]
        assert all(p.raw([x]) == p.quotient([x])["value"] for x in grid)
        return "complete table; raw = quot on 13 grid points"

    def dup_no_table_by_gap():
        p = duplicated()
        gaps = [x for x in range(1, 4) if p.quotient([x])["value"] < p.raw([x])]
        assert gaps == [1, 2, 3]
        return "raw > quot at x = 1, 2, 3, so no complete table exists (sufficiency)"

    def zero_and_descent():
        p = RepairQuotientProblem(1, 1, col([1]), col([1]), [1])
        assert p.verify_zero_test_gap([1], [-1]) == 1
        p.verify_quotient_descent(col([1]), col([1]), 1)
        p.verify_raw_descent(col([0]), 1)
        return "zero-test gap 1; quotient descent with G = (1); raw descent for d0 = 0"

    def line2_family():
        w = [1, 1]
        norms = {str(h): str(verify_splitting(line2(h), w)) for h in (0, Fraction(1, 2), 1, 2)}
        assert norms == {"0": "1", "1/2": "1", "1": "1", "2": "3"}, norms
        lx = _apply(line2(Fraction(1, 2))["L"], [3, 1])
        assert lx == [1, -1]
        p, l, n = sandwich(line2(2), w, [1, 0])
        assert (p, l, n) == (1, 3, 3)
        for h in (0, Fraction(1, 2), 1, 2):
            for x in ([3, 1], [1, 0], [Fraction(-2, 3), 5]):
                sandwich(line2(h), w, x)
        return f"norms {norms}; L(3, 1) = (1, -1) at H = 1/2; H = 2 attains 3 at e1"

    def weighted_seven():
        assert weighted_l1_operator_norm([[1, 0], [2, 1]], [1, 3]) == 7
        assert weighted_l1_operator_norm([], []) == 0
        return "||[[1,0],[2,1]]||_(1,3) = 7"

    def transport():
        T = [[0, 1], [1, 0]]
        verify_transport(T, line2(0)["C"], line2(1)["C"])
        return "swap carries H = 0 to H = 1"

    def extremes():
        I = [[1, 0], [0, 1]]
        full = make_cert(I, 2, I, [[], []], I, [[], []], I, I)
        zero = make_cert([[], []], 0, [[], []], I, I, [], [], [])
        assert verify_splitting(full, [1, 5]) == 0
        assert verify_splitting(zero, [1, 5]) == 1
        return "full image distortion 0, zero image distortion 1"

    def line3():
        cert = line3_uniform()
        n = verify_splitting(cert, [1, 1, 1])
        p, l, _ = sandwich(cert, [1, 1, 1], [1, 0, 0])
        assert n == Fraction(4, 3) and (p, l) == (1, Fraction(4, 3))
        b1 = verify_farkas(thirteen_rows(1), [1] * 13)
        b2 = verify_farkas(thirteen_rows(Fraction(1333, 1000)), [1] * 13)
        assert len(thirteen_rows(1)) == 13 and b1 == -1 and b2 == Fraction(-1, 1000)
        return "uniform splitting attains 4/3 at e1; 13-row certificate at tau = 1 (rhs -1) and 1333/1000"

    def premium():
        r = solve_window(carrier(*PREMIUM), PREMIUM_OMEGA)
        assert (r["v_star"], r["v_closed"], r["premium"], r["status"]) == \
            (4, Fraction(16, 3), Fraction(4, 3), "ActiveClosureFailure"), r
        assert r["curl"] == [-1]
        return "v* = 4, v_closed = 16/3, premium 4/3, ActiveClosureFailure; d1 omega = -1"

    def premium_hand_certificates():
        K = carrier(*PREMIUM)
        verify_span_certificate(K, [Fraction(v) for v in PREMIUM_OMEGA], [0, 2, 1, 1, 1],
                                [-1, Fraction(1, 2), Fraction(1, 2), Fraction(3, 2), Fraction(3, 2)], 4)
        verify_closed_certificate(K, [Fraction(v) for v in PREMIUM_OMEGA],
                                  [0, 2, 1, 1, Fraction(-1, 3)], [-1, 1, 1, 2, 2], [Fraction(1, 3)],
                                  Fraction(16, 3))
        return "hand certificates: (alpha, t) = (0,2,1,1; 1) and (0,2,1,1; -1/3), duals Y, lam = 1/3"

    def review():
        r = solve_window(carrier(*REVIEW), REVIEW_OMEGA)
        assert (r["v_star"], r["v_closed"], r["b1"], r["status"]) == (3, 3, 2, "ClosedResidual"), r
        return "v* = v_closed = 3, b1 = 2, ClosedResidual"

    def bowtie():
        r = solve_window(carrier(*BOWTIE_FILLED), [1] * 6)
        assert (r["phi1"], r["v_star"], r["v_closed"], r["b1"], r["status"]) == \
            (6, 3, 3, 1, "ClosedResidual"), r
        return "bowtie, one lobe filled: Phi1 = 6, v* = v_closed = 3, b1 = 1"

    def filled_triangle():
        r = solve_window(carrier(*FILLED_TRIANGLE), [1, 1, 1])
        assert (r["phi1"], r["v_star"], r["status"]) == (3, 0, "ExactRepair"), r
        return "filled triangle, cyclic omega: Phi1 = 3, v* = 0, ExactRepair"

    def wheel():
        K, omega = wheel13()
        r = solve_window(carrier(*K), omega)
        assert (r["v_star"], r["premium"], r["status"], r["curl"]) == (6, 0, "ClosedResidual", [1]), r
        return "13-edge carrier: d1 omega = 1 (not closed), v* = 6, premium 0, ClosedResidual"

    def one_cell_run():
        for n in range(40):
            a, b = one_cell(n), one_cell(n + 1)
            assert gate(a, b) and a["phi"] == Fraction(1, 2 ** n) and a["r_cl"] == 1
            assert a["phi"] - b["phi"] == Fraction(1, 2 ** (n + 1))
        assert all(one_cell(n)["phi"] != 0 for n in range(41))
        return "Phi1 = Gamma2 = 2^-n for n <= 40, every step accepted, never 0, R_cl = 1"

    def tri_run():
        for n in range(40):
            a, b = tri_state(n), tri_state(n + 1)
            assert gate(a, b) and a["phi"] == Fraction(2, 2 ** n) and a["r_cl"] == 1
        return "triangle: Phi1(delta_n) = 2^(1-n), R_cl = 1, every step accepted"

    def coboundary_edit():
        base = [1, 1, 0]
        shifted = [a + b for a, b in zip(base, tri_d0([0, 0, 5]))]
        assert shifted == [1, 6, 5]
        assert tri_phi(shifted) == tri_phi(base) == 2
        assert sum(abs(v) for v in shifted) == 12 and sum(abs(v) for v in base) == 2
        assert not gate({"phi": tri_phi(base)}, {"phi": tri_phi(shifted)})
        return "(1,1,0) + d0(0,0,5) = (1,6,5): Phi1 stays 2, raw l1 2 -> 12, gate refuses"

    return [("fixture:gamma_duplicated_raw2_quot1", dup_two_vs_one),
            ("fixture:gamma_weighted_raw5_quot3", dup_weighted),
            ("fixture:gamma_farkas_gap", dup_farkas),
            ("fixture:gamma_opposite_vertex_table", opp_table),
            ("fixture:gamma_duplicated_has_gaps", dup_no_table_by_gap),
            ("fixture:gamma_zero_test_and_descent", zero_and_descent),
            ("fixture:splitting_line2_family", line2_family),
            ("fixture:splitting_weighted_norm_seven", weighted_seven),
            ("fixture:splitting_transport", transport),
            ("fixture:splitting_extreme_images", extremes),
            ("fixture:splitting_line3_four_thirds", line3),
            ("fixture:solver_closure_premium", premium),
            ("fixture:solver_closure_premium_hand_certificates", premium_hand_certificates),
            ("fixture:solver_review_counterexample", review),
            ("fixture:solver_bowtie_one_lobe", bowtie),
            ("fixture:solver_filled_triangle_exact", filled_triangle),
            ("fixture:solver_wheel13_zero_premium", wheel),
            ("fixture:policy_one_cell_zeno", one_cell_run),
            ("fixture:policy_triangle_zeno", tri_run),
            ("fixture:policy_coboundary_edit_refused", coboundary_edit)]


def _refusal_cases():
    """Each case breaks one condition; `expect` is the start of the refusal its guard raises, so a
    case refused by any other guard counts as a failure."""
    p = duplicated()
    good = dict(x=[1], u=[-1], residual=[0, 1], dual=[0, 1], value=1)
    K = carrier(*PREMIUM)
    om = [Fraction(v) for v in PREMIUM_OMEGA]
    half = Fraction(1, 2)
    span_y = [-1, half, half, Fraction(3, 2), Fraction(3, 2)]
    span_g = [0, 2, 1, 1, 1]
    closed_g = [0, 2, 1, 1, Fraction(-1, 3)]
    closed_y, closed_lam = [-1, 1, 1, 2, 2], [Fraction(1, 3)]
    ident = RepairQuotientProblem(1, 1, col([1]), col([1]), [1])

    def tampered(cert, C, L):
        c = dict(cert)
        c["C"] = [[Fraction(v) for v in r] for r in C]
        c["L"] = [[Fraction(v) for v in r] for r in L]
        return c

    def uncertified(_rows, _target):
        return {"status": "UNCERTIFIED"}

    cases = [
        ("quotient_dual_outside_box", "dual outside the weight box",
         lambda: p.verify_quotient_certificate(**{**good, "dual": [0, 2]})),
        ("quotient_dual_not_annihilating", "dual does not annihilate A",
         lambda: p.verify_quotient_certificate(**{**good, "dual": [1, 1]})),
        ("quotient_dual_pairing", "dual pairing with D x differs",
         lambda: p.verify_quotient_certificate(**{**good, "dual": [0, 0]})),
        ("quotient_value_understated", "value differs from the weighted norm",
         lambda: p.verify_quotient_certificate(**{**good, "value": 0})),
        ("quotient_residual_mismatch", "residual differs from D x + A u",
         lambda: p.verify_quotient_certificate(**{**good, "residual": [1, 1]})),
        ("vector_wrong_length", "x: expected 1 entries", lambda: p.raw([1, 2])),
        ("matrix_wrong_rows", "D: expected 2 rows",
         lambda: RepairQuotientProblem(1, 1, col([1]), col([1, 0]), [1, 1])),
        ("projection_uncertified", "projection value has no zero-gap dual",
         lambda: weighted_projection([[Fraction(1)]], [Fraction(1)], [Fraction(1)], solver=uncertified)),
        ("vertex_table_missing", "vertex table has no entry", lambda: opposite().verify_vertex_table(OPP_TABLE[:3])),
        ("vertex_table_not_annihilating", "extension for (1, 1) does not annihilate A",
         lambda: opposite().verify_vertex_table(OPP_TABLE[:3] + [((1, 1), [1, 0])])),
        ("vertex_table_misses_restriction", "extension for (1, 1) misses the restriction",
         lambda: opposite().verify_vertex_table(OPP_TABLE[:3] + [((1, 1), [0, 0])])),
        ("vertex_table_duplicate", "vertex table repeats",
         lambda: opposite().verify_vertex_table(OPP_TABLE + [((1, 1), [1, 1])])),
        ("vertex_table_stray_sign", "vertex table has a stray sign vector",
         lambda: opposite().verify_vertex_table(OPP_TABLE + [((0, 1), [0, 0])])),
        ("vertex_sign_bool", "(True, True) is not a sign vector",
         lambda: opposite().verify_vertex_extension((True, True), [1, 1])),
        ("vertex_table_outside_box_for_duplicated", "extension for (-1, -1) leaves the weight box",
         lambda: p.verify_vertex_table([((-1, -1), [0, -2]), ((-1, 1), [0, 0]), ((1, -1), [0, 0]),
                                        ((1, 1), [0, 2])])),
        ("vertex_rows_over_limit", "17 rows exceed", lambda: all_sign_vectors(MAX_VERTEX_ROWS + 1)),
        ("farkas_combination_nonzero", "Farkas combination is nonzero",
         lambda: p.verify_vertex_farkas(**{**DUP_FARKAS, "upper": [0, 2]})),
        ("farkas_negative_multiplier", "a Farkas multiplier is negative",
         lambda: p.verify_vertex_farkas(**{**DUP_FARKAS, "lower": [-1, 0]})),
        ("farkas_on_extendable_vertex", "Farkas bound is not negative",
         lambda: p.verify_vertex_farkas(**{**DUP_FARKAS, "sign": (1, -1)})),
        ("no_value_gap_opposite", "residual norm is not below", lambda: opposite().verify_value_gap([1], [0])),
        ("no_zero_test_gap", "pair does not separate", lambda: ident.verify_zero_test_gap([0], [0])),
        ("raw_descent_fails", "D d0 is nonzero", lambda: ident.verify_raw_descent(col([1]), 1)),
        ("quotient_descent_fails", "D d0 differs from A G",
         lambda: ident.verify_quotient_descent(col([1]), col([2]), 1)),
        ("zero_weight", "a weight is not strictly positive",
         lambda: RepairQuotientProblem(1, 1, col([1, 1]), col([1, 0]), [1, 0])),
        ("float_entry", "D: entry 1.0 is not an exact rational",
         lambda: RepairQuotientProblem(1, 1, col([1.0, 1]), col([1, 0]), [1, 1])),
        ("splitting_inverse_tampered", "S S^-1 = I fails",
         lambda: verify_splitting({**line2(half), "Sinv": [[1, 0], [0, 1]]}, [1, 1])),
        ("splitting_basis_outside_image", "B = d0 F fails",
         lambda: verify_splitting({**line2(0), "d0": [[1], [2]]}, [1, 1])),
        ("splitting_d0_not_in_basis_span", "d0 = B E fails",
         lambda: verify_splitting({**line2(0), "E": [[2]]}, [1, 1])),
        ("splitting_residual_tampered", "C + L = I fails",
         lambda: verify_splitting(tampered(line2(half), line2(half)["C"], [[0, line2(half)["L"][0][1]],
                                                                            line2(half)["L"][1]]), [1, 1])),
        ("splitting_not_idempotent", "C C = C fails",
         lambda: verify_splitting(tampered(line2(0), [[2, 0], [0, 0]], [[-1, 0], [0, 1]]), [1, 1])),
        ("splitting_residual_does_not_kill_d0", "L d0 = 0 fails",
         lambda: verify_splitting(tampered(line2(0), [[1, 0], [0, 0]], [[0, 0], [0, 1]]), [1, 1])),
        ("splitting_projection_of_another_parameter", "C = B (U + H Q) fails",
         lambda: verify_splitting(tampered(line2(0), line2(1)["C"], line2(1)["L"]), [1, 1])),
        ("splitting_zero_weight", "a weight is not strictly positive", lambda: verify_splitting(line2(0), [1, 0])),
        ("sandwich_without_image_condition", "sandwich left inequality",
         lambda: sandwich_bounds([[0]], [[0]], [1], [1], Fraction(1))),
        ("sandwich_norm_understated", "sandwich right inequality",
         lambda: sandwich_bounds(line2(2)["d0"], line2(2)["L"], [1, 1], [1, 0], Fraction(2))),
        ("transport_fails", "T C = C' T fails",
         lambda: verify_transport([[0, 1], [1, 0]], line2(0)["C"], line2(0)["C"])),
        ("farkas13_count", "multiplier count differs", lambda: verify_farkas(thirteen_rows(1), [1] * 12)),
        ("farkas13_negative", "a multiplier is negative",
         lambda: verify_farkas(thirteen_rows(1), [1] * 12 + [-1])),
        ("farkas13_tampered", "multiplier combination is nonzero",
         lambda: verify_farkas(thirteen_rows(1), [1] * 12 + [0])),
        ("farkas13_at_four_thirds", "combined right-hand side is not negative",
         lambda: verify_farkas(thirteen_rows(Fraction(4, 3)), [1] * 13)),
        ("premium_span_value_off_residual", "span certificate: value differs from the residual norm",
         lambda: verify_span_certificate(K, om, span_g, span_y, 5)),
        ("premium_span_dual_outside_box", "span certificate: dual outside the weight box",
         lambda: verify_span_certificate(K, om, [0, Fraction(6, 7), Fraction(3, 7), Fraction(3, 7), Fraction(3, 7)],
                                         [-2, 1, 1, 3, 3], 8)),
        ("premium_span_dual_not_annihilating", "span certificate: dual does not annihilate",
         lambda: verify_span_certificate(K, om, span_g, [-1, 0, 0, Fraction(3, 2), Fraction(3, 2)], 4)),
        ("premium_span_dual_value_off", "span certificate: dual value differs",
         lambda: verify_span_certificate(K, om, [0] * 5, span_y, 11)),
        ("premium_unclosed_residual_as_closed", "closed certificate: residual is not closed",
         lambda: verify_closed_certificate(K, om, span_g, closed_y, closed_lam, 4)),
        ("premium_closed_value_understated", "closed certificate: value differs from the residual norm",
         lambda: verify_closed_certificate(K, om, closed_g, closed_y, closed_lam, 5)),
        ("premium_closed_dual_outside_box", "closed certificate: dual outside the weight box",
         lambda: verify_closed_certificate(K, om, closed_g, [0, 2, 2, 2, 2], [Fraction(4, 3)], Fraction(16, 3))),
        ("premium_closed_dual_not_annihilating", "closed certificate: Y - d1^T lam does not annihilate",
         lambda: verify_closed_certificate(K, om, closed_g, [-1, 1, 1, 3, 1], closed_lam, Fraction(16, 3))),
        ("premium_closed_dual_value_off", "closed certificate: dual value differs",
         lambda: verify_closed_certificate(K, om, [0, 0, 0, 0, Fraction(-1, 3)], closed_y, closed_lam,
                                           Fraction(34, 3))),
        ("carrier_endpoint_outside", "edge endpoint outside", lambda: carrier(2, [(0, 2, 1)], [])),
        ("carrier_self_loop", "self-loop", lambda: carrier(2, [(0, 0, 1), (0, 1, 1)], [])),
        ("carrier_zero_weight", "edge weight is not a positive int", lambda: carrier(2, [(0, 1, 0)], [])),
        ("carrier_reversed_duplicate", "parallel or reversed duplicate edge",
         lambda: carrier(3, unit([(0, 1), (1, 0), (1, 2)]), [])),
        ("carrier_degenerate_face", "degenerate face",
         lambda: carrier(3, unit([(0, 1), (1, 2), (2, 0)]), [(0, 1, 1)])),
        ("carrier_duplicate_face", "duplicate face",
         lambda: carrier(3, unit([(0, 1), (1, 2), (2, 0)]), [(0, 1, 2), (1, 2, 0)])),
        ("carrier_face_side_missing", "face side is not a declared edge",
         lambda: carrier(3, unit([(0, 1), (1, 2)]), [(0, 1, 2)])),
        ("omega_float", "omega: entry 1.0 is not an exact rational",
         lambda: solve_window(carrier(*PREMIUM), [-1, 0, 0, 1.0, 1])),
        ("triangle_phi_dual_outside_box", "triangle Phi1 certificate: dual outside the unit box",
         lambda: verify_tri_phi([1, 1, 0], [0, 1, 2], [2, 2, -2])),
        ("triangle_phi_dual_not_annihilating", "triangle Phi1 certificate: dual does not annihilate d0",
         lambda: verify_tri_phi([1, 1, 0], [0, 1, 2], [1, 1, 0])),
        ("triangle_phi_repair_not_optimal", "triangle Phi1 certificate: dual value differs",
         lambda: verify_tri_phi([1, 1, 0], [0, 0, 5], [1, 1, -1])),
        ("r_cl_at_zero", "R_cl is undefined when Phi1 = 0", lambda: r_cl(0, 0)),
        ("policy_uniform_decrement", "no uniform decrement: drop 2^-4 < 1/8",
         lambda: uniform_decrement(Fraction(1, 8))),
        ("policy_uniform_decrement_below_any_window", "no uniform decrement: drop 2^-51 < 1/1125899906842624",
         lambda: uniform_decrement(Fraction(1, 2 ** 50))),
        ("policy_uniform_decrement_huge_epsilon", "no uniform decrement: drop 2^-1 < 7",
         lambda: uniform_decrement(7)),
        ("policy_nonpositive_epsilon", "a nonpositive epsilon is not a uniform drop", lambda: uniform_decrement(0)),
        ("policy_index_not_int", "index is not a nonnegative int", lambda: one_cell_phi(-1)),
        ("policy_index_window", "index outside the checked window 0..40", lambda: one_cell(41)),
        ("policy_triangle_index_window", "index outside the checked window 0..40", lambda: tri_state(41)),
        ("solver_thirty_edge_over_active_set_cap", "active-set cap exceeded", _thirty_edge),
    ]
    return [("refusal:" + name, fn, expect) for name, expect, fn in cases]


def _thirty_edge():
    n = 15
    edges = [(i, (i + 1) % n) for i in range(n)] + [(i, (i + 2) % n) for i in range(n)]
    faces = [(i, (i + 1) % n, (i + 2) % n) for i in range(n)]
    solve_window(carrier(n, unit(edges), faces), [1] * n + [0] * n)


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, fn, expect in _refusal_cases():
        try:
            fn()
            detail, ok = "NOT refused", False
        except Refusal as exc:
            ok = str(exc).startswith(expect)
            detail = f"refused: {exc}" if ok else f"refused by another guard: {exc} (expected: {expect})"
        except Exception as exc:  # a wrong failure type is not a refusal
            detail, ok = f"crashed instead of refusing: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "refuse", "ok": ok, "detail": detail})
    return out


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    res = run_cases()
    good = all(r["ok"] for r in res)
    if args.json:
        print(json.dumps({"label": "FINITE_COMPUTATION", "ok": good, "cases": res}, indent=1))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
