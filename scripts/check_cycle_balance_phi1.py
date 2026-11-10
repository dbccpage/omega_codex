#!/usr/bin/env python3
"""Exact check of integer cycle balance (Smith normal form) and of Phi1 (L1 repair
distance over the rationals, unit weights). Every figure is FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; no legacy data
file is loaded and nothing is copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120, pfp/infrastructure/exact_math.py:
  `ExactIntegerSmithNormalFormSolver.evaluate_genesis_cycle_balance` (the divisibility
  verdict, the replayed preimage, the cocycle witness) and
  `ExactRationalSolver.compute_phi1` (active-set enumeration, cap 100000).
- PFP 8050c66...: pfp/infrastructure/retraction_benchmark.py `BENCHMARK_INSTANCES`
  (six integer difference-constraint graphs, rebuilt below as literals) and
  pfp/infrastructure/yaml/cycle_balance/ (the K0 chord square problem).

Legacy status, recorded and not hidden. At the pinned revision the Phi1 path of
exact_math.py raises NameError, so `compute_phi1` never ran there. Phi1 is therefore
RECONSTRUCTED here from its description (task, class and cost below), not ported.
The repository stores no verified receipt for the chord-square candidate (receipt 04 is
UNVERIFIED), so no legacy verdict is reproduced; every verdict below is computed here.
The legacy balance check took the cocycle row straight from U without re-checking it
against d2; here the row is re-checked independently against d2 and z.

Cycle balance. Data: integer matrices d1 (vertices x edges) and d2 (edges x faces) with
d1 d2 = 0 (checked), and an integer 1-chain z with d1 z = 0 (checked). Compute
U d2 V = D with U, V unimodular (determinant +-1 and the product identity re-checked)
and D diagonal. z lies in the image of d2 over Z iff for every i, (U z)_i is divisible
by d_i and (U z)_i = 0 where d_i = 0. BALANCED returns c = V y with d2 c = z, replayed.
OBSTRUCTED returns a witness (u, M): a row u of U and a modulus M (M = 0 for a free
row, M = d_i > 1 for a torsion row) such that u d2 = 0 (mod M) and u . z != 0 (mod M).
Both are re-checked from d2 and z alone. For M = 0 this is the statement behind
`WitnessedDifference.GuardedChainTransport.Cochain.nonzero_pairing_not_boundary`
in lean4/WitnessedDifference/GuardedChainTransport.lean (a closed
cochain with nonzero value on z shows z is not a boundary). The torsion case is
checked here only; it is not claimed as a Lean statement. `kind` names the class of
the returned witness: a free row is preferred when one exists (so a cycle that is not
even a rational boundary is never labelled torsion); otherwise the first torsion row.
Not carried from the legacy verdict: h1_free_rank, the full list of torsion
coefficients, and the free witness reported next to a torsion one.

Phi1. TASK: the least L1 distance from w to the image of d0. COMPARISON CLASS:
rational potentials a (all of Q^n), unit weights. COST MEASURE: sum_e |w_e - (d0 a)_e|.
Method: enumerate sets of rank(d0) independent rows forced to zero residual, solve
exactly, keep the least cost; 0 if w is in the image. A hard cap on the number of
active sets (default 100000, as in the source) refuses larger instances. The value is
then certified by an independent zero-gap dual: y with |y_e| <= 1, d0^T y = 0 and
y . w equal to the cost. A value with no matching dual is reported UNCERTIFIED, never
as the optimum. Weak duality gives y . w <= Phi1 for every feasible y.
Known limit: the dual search sets y_e = sign(residual) off the active set, so at a
degenerate optimum (a zero residual off the active set) it can miss an existing dual
and report UNCERTIFIED for an optimal value (fixture phi1_degenerate_uncertified).
`verify_dual` is a dual feasibility and value check (a lower bound); the zero-gap
statement belongs to `phi1`, which passes an attained primal cost. `verify_snf` checks
unimodularity, the product identity, diagonality, signs and the divisibility chain.

Not checked: anything beyond these finite matrices; no floats are accepted (floats and
bools are refused); no claim about real potentials.

Usage: python3 scripts/check_cycle_balance_phi1.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial
control is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
EDU_SNF = ROOT / "education/3_minimal_symbol_systems/domains/mathematics/code/smith_normal_form.py"
PHI1_CAP = 100000


class Refusal(Exception):
    """An input or a certificate was rejected."""


# ---------------------------------------------------------------- basic matrices
def _is_int(x):
    return type(x) is int


def _check_int_matrix(M, name):
    if not isinstance(M, (list, tuple)) or not M:
        raise Refusal(f"{name}: not a nonempty matrix")
    width = len(M[0]) if isinstance(M[0], (list, tuple)) else -1
    for row in M:
        if not isinstance(row, (list, tuple)) or len(row) != width or width < 1:
            raise Refusal(f"{name}: ragged or empty rows")
        for x in row:
            if not _is_int(x):
                raise Refusal(f"{name}: entry {x!r} is not an exact int")
    return [list(r) for r in M]


def _check_int_vec(v, name, n):
    if not isinstance(v, (list, tuple)) or len(v) != n:
        raise Refusal(f"{name}: wrong length")
    for x in v:
        if not _is_int(x):
            raise Refusal(f"{name}: entry {x!r} is not an exact int")
    return list(v)


def mat_mul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def mat_vec(A, x):
    return [sum(a * b for a, b in zip(row, x)) for row in A]


def vec_mat(u, A):
    return [sum(u[i] * A[i][j] for i in range(len(A))) for j in range(len(A[0]))]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def det_exact(M):
    """Determinant by Fraction elimination."""
    n = len(M)
    A = [[Fraction(x) for x in r] for r in M]
    d = Fraction(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return 0
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            if f:
                A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    assert d.denominator == 1
    return int(d)


# ---------------------------------------------------------------- Smith normal form
def snf(A):
    """Return (U, D, V) with U A V = D, U and V unimodular, D diagonal with
    d_0 | d_1 | ... and d_i >= 0."""
    m, n = len(A), len(A[0])
    D = [r[:] for r in A]
    U = [[int(i == j) for j in range(m)] for i in range(m)]
    V = [[int(i == j) for j in range(n)] for i in range(n)]

    def radd(dst, src, q):  # row dst -= q * row src
        D[dst] = [a - q * b for a, b in zip(D[dst], D[src])]
        U[dst] = [a - q * b for a, b in zip(U[dst], U[src])]

    def cadd(dst, src, q):  # col dst -= q * col src
        for r in range(m):
            D[r][dst] -= q * D[r][src]
        for r in range(n):
            V[r][dst] -= q * V[r][src]

    for t in range(min(m, n)):
        while True:
            cells = [(abs(D[i][j]), i, j) for i in range(t, m) for j in range(t, n) if D[i][j]]
            if not cells:
                break
            _, i, j = min(cells)
            D[t], D[i] = D[i], D[t]
            U[t], U[i] = U[i], U[t]
            for r in range(m):
                D[r][t], D[r][j] = D[r][j], D[r][t]
            for r in range(n):
                V[r][t], V[r][j] = V[r][j], V[r][t]
            p = D[t][t]
            for i in range(t + 1, m):
                if D[i][t]:
                    radd(i, t, D[i][t] // p)
            for j in range(t + 1, n):
                if D[t][j]:
                    cadd(j, t, D[t][j] // p)
            if any(D[i][t] for i in range(t + 1, m)) or any(D[t][j] for j in range(t + 1, n)):
                continue
            bad = next((i for i in range(t + 1, m) for j in range(t + 1, n) if D[i][j] % p), None)
            if bad is None:
                break
            radd(t, bad, -1)  # row t += row bad, then reduce again
        if D[t][t] < 0:
            D[t] = [-x for x in D[t]]
            U[t] = [-x for x in U[t]]
    return U, D, V


def verify_snf(A, U, D, V):
    m, n = len(A), len(A[0])
    if det_exact(U) not in (1, -1) or det_exact(V) not in (1, -1):
        raise Refusal("U or V is not unimodular")
    if mat_mul(mat_mul(U, A), V) != D:
        raise Refusal("U d2 V != D")
    for i in range(m):
        for j in range(n):
            if i != j and D[i][j] != 0:
                raise Refusal("D is not diagonal")
    ds = [D[i][i] for i in range(min(m, n))]
    if any(d < 0 for d in ds):
        raise Refusal("D has a negative entry")
    nz = [d for d in ds if d]
    if any(b % a for a, b in zip(nz, nz[1:])) or ds != nz + [0] * (len(ds) - len(nz)):
        raise Refusal("D breaks the divisibility chain")


# ---------------------------------------------------------------- cycle balance
def check_complex(d1, d2, z):
    d1 = _check_int_matrix(d1, "d1")
    d2 = _check_int_matrix(d2, "d2")
    if len(d1[0]) != len(d2):
        raise Refusal("d1 columns != d2 rows")
    if any(any(r) for r in mat_mul(d1, d2)):
        raise Refusal("d1 d2 != 0")
    z = _check_int_vec(z, "z", len(d2))
    if any(mat_vec(d1, z)):
        raise Refusal("z is not a cycle (d1 z != 0)")
    return d1, d2, z


def verify_preimage(d2, z, c):
    c = _check_int_vec(c, "c", len(d2[0]))
    if mat_vec(d2, c) != list(z):
        raise Refusal("forged preimage: d2 c != z")


def verify_cocycle_witness(d2, z, u, modulus):
    """u d2 == 0 and u . z != 0 modulo `modulus` (modulus 0 means exactly)."""
    u = _check_int_vec(u, "u", len(d2))
    if not _is_int(modulus) or modulus < 0:
        raise Refusal("bad modulus")
    r, p = vec_mat(u, d2), dot(u, z)
    if modulus == 0:
        ok_ann, ok_val = not any(r), p != 0
    else:
        ok_ann, ok_val = all(x % modulus == 0 for x in r), p % modulus != 0
    if not ok_ann:
        raise Refusal("forged cocycle row: u d2 does not vanish")
    if not ok_val:
        raise Refusal("witness row does not separate z: u . z vanishes")


def cycle_balance(d1, d2, z):
    d1, d2, z = check_complex(d1, d2, z)
    U, D, V = snf(d2)
    verify_snf(d2, U, D, V)
    m, n = len(d2), len(d2[0])
    Uz = mat_vec(U, z)
    y = [0] * n
    tors = None
    for i in range(m):
        d = D[i][i] if i < min(m, n) else 0
        if d == 0:
            if Uz[i] != 0:
                verify_cocycle_witness(d2, z, U[i], 0)
                return {"verdict": "OBSTRUCTED", "kind": "free", "row": U[i], "modulus": 0}
        elif Uz[i] % d:
            tors = tors or (U[i], d)
        else:
            y[i] = Uz[i] // d
    if tors:
        verify_cocycle_witness(d2, z, tors[0], tors[1])
        return {"verdict": "OBSTRUCTED", "kind": "torsion", "row": tors[0], "modulus": tors[1]}
    c = mat_vec(V, y)
    verify_preimage(d2, z, c)
    return {"verdict": "BALANCED", "preimage": c, "invariant_factors": [D[i][i] for i in range(min(m, n)) if D[i][i]]}


def edu_cross_check(d2):
    """Compare invariant factors with the education Smith normal form."""
    spec = importlib.util.spec_from_file_location("edu_snf", EDU_SNF)
    mod = importlib.util.module_from_spec(spec)
    sys.modules.setdefault("edu_snf", mod)
    spec.loader.exec_module(mod)
    r = mod.SmithNormalForm.decompose(d2)
    _, D, _ = snf(d2)
    mine = [D[i][i] for i in range(min(len(D), len(D[0]))) if D[i][i]]
    if [abs(x) for x in r.invariant_factors] != mine:
        raise Refusal("education SNF disagrees")
    return mine


# ---------------------------------------------------------------- exact linear solve
def solve_exact(A, b):
    """Solve A x = b over Q (free variables 0); None when inconsistent."""
    m, n = len(A), len(A[0])
    M = [[Fraction(x) for x in A[i]] + [Fraction(b[i])] for i in range(m)]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        M[r] = [x / M[r][c] for x in M[r]]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        piv.append(c)
        r += 1
    if any(M[i][n] != 0 for i in range(r, m)):
        return None
    x = [Fraction(0)] * n
    for i, c in enumerate(piv):
        x[c] = M[i][n]
    return x


def rank_exact(A):
    m, n = len(A), len(A[0])
    M = [[Fraction(x) for x in r] for r in A]
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if M[i][c] != 0), None)
        if p is None:
            continue
        M[r], M[p] = M[p], M[r]
        for i in range(r + 1, m):
            if M[i][c] != 0:
                f = M[i][c] / M[r][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[r])]
        r += 1
    return r


# ---------------------------------------------------------------- Phi1
def _frac_matrix(d0, w):
    if not isinstance(d0, (list, tuple)) or not d0:
        raise Refusal("d0: not a nonempty matrix")
    for row in d0:
        if not isinstance(row, (list, tuple)) or len(row) != len(d0[0]) or not row:
            raise Refusal("d0: ragged rows")
        for x in row:
            if type(x) not in (int, Fraction):
                raise Refusal(f"d0: entry {x!r} is not an exact rational")
    if not isinstance(w, (list, tuple)) or len(w) != len(d0):
        raise Refusal("w: wrong length")
    for x in w:
        if type(x) not in (int, Fraction):
            raise Refusal(f"w: entry {x!r} is not an exact rational")
    return [[Fraction(x) for x in r] for r in d0], [Fraction(x) for x in w]


def l1_cost(d0, w, a):
    return sum(abs(w[e] - dot(d0[e], a)) for e in range(len(d0)))


def verify_dual(d0, w, y, value):
    """Dual feasibility and value check: |y_e| <= 1, d0^T y = 0, y . w == value."""
    if type(value) not in (int, Fraction):
        raise Refusal("dual: claimed value is not an exact rational")
    d0, w = _frac_matrix(d0, w)
    if not isinstance(y, (list, tuple)) or len(y) != len(d0):
        raise Refusal("dual: wrong length")
    y = [Fraction(v) if type(v) in (int, Fraction) else None for v in y]
    if any(v is None for v in y):
        raise Refusal("dual: non-rational entry")
    if any(abs(v) > 1 for v in y):
        raise Refusal("forged dual: outside the box |y_e| <= 1")
    if any(sum(y[e] * d0[e][j] for e in range(len(d0))) != 0 for j in range(len(d0[0]))):
        raise Refusal("forged dual: d0^T y != 0")
    if dot(y, w) != Fraction(value):
        raise Refusal("forged dual: y . w differs from the claimed value")


def phi1(d0, w, cap=PHI1_CAP):
    d0, w = _frac_matrix(d0, w)
    m, n = len(d0), len(d0[0])
    r = rank_exact(d0)
    count = comb(m, r)
    if count > cap:
        raise Refusal(f"active-set cap exceeded: C({m},{r}) = {count} > {cap}")
    a0 = solve_exact(d0, w)
    if r == 0 and a0 is None:
        y0 = [Fraction((x > 0) - (x < 0)) for x in w]
        verify_dual(d0, w, y0, sum(abs(x) for x in w))
        return {"value": sum(abs(x) for x in w), "status": "CERTIFIED", "a": [Fraction(0)] * n,
                "y": y0, "active_sets": 1, "rank": 0}
    if a0 is not None:
        return {"value": Fraction(0), "status": "CERTIFIED", "a": a0, "y": [Fraction(0)] * m,
                "active_sets": 0, "rank": r}
    best, bests = None, []
    for S in combinations(range(m), r):
        rows = [d0[e] for e in S]
        if rank_exact(rows) < r:
            continue
        a = solve_exact(rows, [w[e] for e in S])
        c = l1_cost(d0, w, a)
        if best is None or c < best:
            best, bests = c, [(S, a)]
        elif c == best:
            bests.append((S, a))
    value, y, a_opt = best, None, bests[0][1]
    for S, a in bests:
        res = [w[e] - dot(d0[e], a) for e in range(m)]
        rest = [e for e in range(m) if e not in S]
        sgn = {e: (res[e] > 0) - (res[e] < 0) for e in rest}
        # d0_S^T y_S = - d0_rest^T sgn
        At = [[d0[e][j] for e in S] for j in range(n)]
        rhs = [-sum(sgn[e] * d0[e][j] for e in rest) for j in range(n)]
        ys = solve_exact(At, rhs) if S else ([] if not any(rhs) else None)
        if ys is None:
            continue
        cand = [Fraction(0)] * m
        for k, e in enumerate(S):
            cand[e] = ys[k]
        for e in rest:
            cand[e] = Fraction(sgn[e])
        try:
            verify_dual(d0, w, cand, value)
        except Refusal:
            continue
        y, a_opt = cand, a
        break
    return {"value": value, "status": "CERTIFIED" if y is not None else "UNCERTIFIED",
            "a": a_opt, "y": y, "active_sets": len(bests), "rank": r}


# ---------------------------------------------------------------- fixtures
# K0 chord square: V=4, E=5 (e0:0->1, e1:1->2, e2:2->3, e3:3->0, e4:0->2); d1[v][e].
K0_D1 = [[-1, 0, 0, 1, -1],
         [1, -1, 0, 0, 0],
         [0, 1, -1, 0, 1],
         [0, 0, 1, -1, 0]]
K0_D2 = [[1], [1], [0], [0], [-1]]          # f0 = e0 + e1 - e4
K0_Z = [0, 0, 1, 1, 1]                       # e2 + e3 + e4
K0_D2_WITH_F1 = [[1, 0], [1, 0], [0, 1], [0, 1], [-1, 1]]


def rp2_data():
    """6-vertex RP^2 from the education module; z = first triangle of K6 that is not a face."""
    spec = importlib.util.spec_from_file_location("edu_snf_rp2", EDU_SNF)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    _, d1, d2 = mod.build_rp2_complex()
    edges = []
    for j in range(len(d1[0])):
        u = next(i for i in range(len(d1)) if d1[i][j] == -1)
        v = next(i for i in range(len(d1)) if d1[i][j] == 1)
        edges.append((u, v))
    faces = {(0, 1, 2), (1, 2, 3), (2, 3, 4), (0, 3, 4), (0, 1, 4), (0, 2, 5), (2, 4, 5), (1, 4, 5), (1, 3, 5), (0, 3, 5)}
    a, b, c = next(t for t in combinations(range(6), 3) if t not in faces)
    z = [0] * len(edges)
    for p, q in ((a, b), (b, c), (c, a)):
        e = edges.index((min(p, q), max(p, q)))
        z[e] += 1 if p < q else -1
    return d1, d2, z


def graph_rows(vertices, edges):
    """Difference-constraint graph as (d0, w): row of edge (u,v,c) has -1 at u, +1 at v; w = c."""
    ix = {v: i for i, v in enumerate(vertices)}
    d0 = [[0] * len(vertices) for _ in edges]
    for e, (u, v, _) in enumerate(edges):
        d0[e][ix[u]] -= 1
        d0[e][ix[v]] += 1
    return d0, [c for _, _, c in edges]


GRAPHS = [  # (task id, vertices, edges, consistent?)
    ("retract_01_tree_clean", "ABC", [("A", "B", 2), ("B", "C", 3)], True),
    ("retract_02_triangle_clean", "ABC", [("A", "B", 2), ("B", "C", 3), ("A", "C", 5)], True),
    ("retract_03_triangle_poisoned", "ABC", [("A", "B", 2), ("B", "C", 3), ("A", "C", 6)], False),
    ("retract_04_diamond_clean", "ABCD", [("A", "B", 1), ("B", "D", 4), ("A", "C", 2), ("C", "D", 3)], True),
    ("retract_05_diamond_entangled_poisoned", "ABCD",
     [("A", "B", 1), ("B", "D", 4), ("A", "C", 2), ("C", "D", 4)], False),
    ("retract_06_k4_rank3_poisoned", "ABCD",
     [("A", "B", 1), ("B", "C", 2), ("C", "A", -3), ("B", "D", 3), ("D", "C", -2), ("A", "D", 4)], False),
]

# ---------------------------------------------------------------- cases
def _valid_cases():
    def k0_free():
        r = cycle_balance(K0_D1, K0_D2, K0_Z)
        assert r["verdict"] == "OBSTRUCTED" and r["kind"] == "free", r
        return f"OBSTRUCTED free, row {r['row']}"

    def k0_balanced():
        d2 = K0_D2_WITH_F1
        r = cycle_balance(K0_D1, d2, K0_Z)
        assert r["verdict"] == "BALANCED" and mat_vec(d2, r["preimage"]) == K0_Z, r
        return f"BALANCED, preimage {r['preimage']}"

    def k0_boundary():
        r = cycle_balance(K0_D1, K0_D2, [1, 1, 0, 0, -1])
        assert r["verdict"] == "BALANCED" and r["preimage"] == [1], r
        return f"BALANCED, preimage {r['preimage']}"

    def moore():
        r = cycle_balance([[0]], [[2]], [1])
        r2 = cycle_balance([[0]], [[2]], [2])
        assert r["verdict"] == "OBSTRUCTED" and r["kind"] == "torsion" and r["modulus"] == 2, r
        assert r2["verdict"] == "BALANCED" and r2["preimage"] == [1], r2
        return "z=1 OBSTRUCTED mod 2, 2z BALANCED"

    def rp2():
        d1, d2, z = rp2_data()
        r = cycle_balance(d1, d2, z)
        r2 = cycle_balance(d1, d2, [2 * x for x in z])
        assert r["verdict"] == "OBSTRUCTED" and r["kind"] == "torsion" and r["modulus"] == 2, r
        assert r2["verdict"] == "BALANCED", r2
        assert edu_cross_check(d2) == [1] * 9 + [2], edu_cross_check(d2)
        return "z OBSTRUCTED mod 2, 2z BALANCED; invariant factors 1x9, 2 match education SNF"

    def snf_random():
        import random
        rnd = random.Random(15)
        for _ in range(40):
            m, n = rnd.randint(1, 4), rnd.randint(1, 4)
            A = [[rnd.randint(-5, 5) for _ in range(n)] for _ in range(m)]
            U, D, V = snf(A)
            verify_snf(A, U, D, V)
            ds = [D[i][i] for i in range(min(m, n)) if D[i][i]]
            if any(d <= 0 for d in ds) or any(ds[i + 1] % ds[i] for i in range(len(ds) - 1)):
                raise Refusal("SNF divisibility chain broken")
        return "40 random matrices: U A V = D, det +-1, chain d_i | d_(i+1)"

    def mixed():
        r = cycle_balance([[0, 0]], [[2], [0]], [1, 1])
        assert r["kind"] == "free", r
        return "torsion row and free row present: free witness preferred"

    def degenerate():
        d0, w = [[-1, 1]] * 4, [0, 0, 1, 1]
        r = phi1(d0, w)
        assert r["value"] == 2 and r["status"] == "UNCERTIFIED" and r["y"] is None, r
        verify_dual(d0, w, [-1, -1, 1, 1], 2)  # a dual exists; the search misses it
        return "value 2, UNCERTIFIED (known limit); a dual exists and verifies"

    def rank0():
        r = phi1([[0], [0]], [1, -2])
        assert r["value"] == 3 and r["status"] == "CERTIFIED" and r["y"] == [1, -1], r
        return "rank 0: Phi1 = sum |w| = 3, dual y = sign(w)"

    cases = [("fixture:mixed_free_and_torsion_prefers_free", mixed),
             ("fixture:phi1_degenerate_uncertified", degenerate),
             ("fixture:phi1_rank_zero", rank0),
             ("fixture:k0_chord_square_free_obstruction", k0_free),
             ("fixture:k0_chord_square_boundary", k0_boundary),
             ("fixture:k0_attach_f1_balanced", k0_balanced),
             ("fixture:moore_space_torsion", moore),
             ("fixture:rp2_torsion", rp2),
             ("fixture:snf_random_matrices", snf_random)]

    def graph_case(tid, vs, es, consistent):
        def run():
            d0, w = graph_rows(vs, es)
            r = phi1(d0, w)
            assert r["status"] == "CERTIFIED", r
            assert (r["value"] == 0) == consistent, r
            if consistent:
                assert l1_cost(d0, [Fraction(x) for x in w], r["a"]) == 0
                return "CONSISTENT, potential " + str([str(x) for x in r["a"]])
            verify_dual(d0, w, r["y"], r["value"])
            return f"INCONSISTENT, Phi1 = {r['value']}, dual y = {[str(v) for v in r['y']]}"
        return (f"fixture:{tid}", run)

    cases += [graph_case(*g) for g in GRAPHS]
    return cases


def _refusal_cases():
    k4 = graph_rows(GRAPHS[5][1], GRAPHS[5][2])
    tri = graph_rows(GRAPHS[2][1], GRAPHS[2][2])
    good = phi1(*tri)
    y_good = good["y"]

    def bad_d1d2():
        cycle_balance([[1, 0, 0, 0]], [[1], [0], [0], [0]], [0, 0, 0, 0])

    def bad_cycle():
        cycle_balance(K0_D1, K0_D2, [1, 0, 0, 0, 0])

    def forged_preimage():
        verify_preimage(K0_D2_WITH_F1, K0_Z, [1, 0])

    def forged_row():
        verify_cocycle_witness(K0_D2, K0_Z, [0, 0, 1, 0, 1], 0)

    def forged_row_nonseparating():
        verify_cocycle_witness(K0_D2, [1, 1, 0, 0, -1], [0, 0, 0, 0, 0], 0)

    def dual_box():
        verify_dual(*tri, [2 * v for v in y_good], 2 * good["value"])

    def dual_not_annihilated():
        verify_dual(*tri, [1, 0, 0], tri[1][0])

    def dual_wrong_value():
        verify_dual(*tri, y_good, good["value"] + 1)

    def dual_zero_gap():
        verify_dual(*k4, [0] * 6, phi1(*k4)["value"])

    def cap():
        phi1(*k4, cap=19)

    def cap_default():
        rows = [[int(i == j) for j in range(25)] for i in range(25)]
        rows += [[int(j in (i % 25, (i + 1) % 25)) for j in range(25)] for i in range(35)]
        phi1(rows, [1] * 60)  # rank 25 of 60 rows: C(60,25) is far above 100000

    def snf_unimod():
        verify_snf([[1]], [[2]], [[2]], [[1]])

    def snf_product():
        verify_snf([[2]], [[1]], [[4]], [[1]])

    def snf_nondiag():
        verify_snf([[1, 1], [0, 1]], [[1, 0], [0, 1]], [[1, 1], [0, 1]], [[1, 0], [0, 1]])

    def snf_negative():
        verify_snf([[-2]], [[1]], [[-2]], [[1]])

    def snf_chain():
        verify_snf([[2, 0], [0, 3]], [[1, 0], [0, 1]], [[2, 0], [0, 3]], [[1, 0], [0, 1]])

    def dual_float_value():
        verify_dual(*tri, y_good, 1.0)

    def float_snf():
        cycle_balance(K0_D1, K0_D2, [0, 0, 1.0, 1, 1])

    def float_phi1():
        phi1([[1, 0]], [0.5])

    def float_matrix():
        cycle_balance([[0.0]], [[2]], [1])

    return [("refusal:d1_d2_nonzero", bad_d1d2), ("refusal:z_not_a_cycle", bad_cycle),
            ("refusal:forged_preimage", forged_preimage), ("refusal:forged_cocycle_row", forged_row),
            ("refusal:cocycle_row_does_not_separate", forged_row_nonseparating),
            ("refusal:forged_dual_outside_box", dual_box),
            ("refusal:forged_dual_not_annihilated", dual_not_annihilated),
            ("refusal:forged_dual_wrong_value", dual_wrong_value),
            ("refusal:dual_below_optimum_zero_gap", dual_zero_gap),
            ("refusal:active_set_cap_exceeded", cap),
            ("refusal:active_set_default_cap_exceeded", cap_default),
            ("refusal:snf_not_unimodular", snf_unimod), ("refusal:snf_wrong_product", snf_product),
            ("refusal:snf_not_diagonal", snf_nondiag), ("refusal:snf_negative_entry", snf_negative),
            ("refusal:snf_broken_chain", snf_chain), ("refusal:dual_float_value", dual_float_value),
            ("refusal:float_in_z", float_snf), ("refusal:float_in_d1", float_matrix),
            ("refusal:float_in_phi1", float_phi1)]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, fn in _refusal_cases():
        try:
            fn()
            detail, ok = "NOT refused", False
        except Refusal as exc:
            detail, ok = f"refused: {exc}", True
        except Exception as exc:  # wrong failure type is not a refusal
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
