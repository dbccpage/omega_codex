#!/usr/bin/env python3
"""Exact census of the discretised unordered two-point configuration complex UD_2(G):
ranks over Q and F2, Betti numbers, and the Z/2 torsion of H_1, with certificates that
are re-checked without the builder. Every figure is FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; no legacy data
file is loaded and nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795, code/python/src/qm/pauli_spin_stat.py
  (`analyze_conf2_graph`, `_build_square_2complex_boundaries`, the P3 / K_{1,3} / C4 /
  K4 / K5 census and `_check_conf2_c4_k4_k5`);
  dag/derivations/17_finite_qcd/tfq_0036_report_the_rust_and_lean_k5_torsion_rank_not_the_opening_paragraph_s.md,
  dag/derivations/17_finite_qcd/pauli_spin_statistics_graph_finite_map.md and
  lean4/FiniteQM.lean (`graph_conf2_exchange_betti_and_character_collapse`, which only
  does integer arithmetic on hard-coded ranks).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
  code/rust/core_quantum_physics/src/pauli_spin_statistics_graph.rs (the same census).

The complex. G is a finite simple graph on vertices 0..n-1. Vertices of UD_2(G) are the
2-subsets {a, b}; an edge moves one token along a graph edge {x, y} while the other token
sits at z not in {x, y}, oriented {x, z} -> {y, z} for x < y; a square is a pair of
disjoint graph edges e1 = {a1, b1} < e2 = {a2, b2}, with boundary
E(a2; e1) + E(b1; e2) - E(b2; e1) - E(a1; e2). d1 is vertices x edges, d2 is edges x
squares, d1 d2 = 0 is checked.

Computed, per graph: (V, E, F); rank d1 and rank d2 over Q (Fraction elimination,
`rank_exact` of scripts/check_cycle_balance_phi1.py) and over F2 (xor elimination); the
Betti numbers b0, b1, b2 over Q and over F2; the first Betti number of the 1-skeleton,
E - V + b0 (the legacy "betti_1"); the Smith normal form U d2 V = D of d2 over Z (the
`snf` and `verify_snf` of scripts/check_cycle_balance_phi1.py, reused, not copied); the
torsion of H_1(UD_2(G); Z), which is the torsion of coker d2 (C_1 / ker d1 is free), read
from the invariant factors d_i > 1.

Certificates, re-checked by `verify_certificate` from d1, d2 and the certificate alone:
* rank r of a matrix M over Q or F2: an r x r minor with nonzero (odd) determinant (rank
  at least r) and cols - r kernel vectors whose entries at declared free columns form a
  nonsingular (odd) diagonal block (rank at most r);
* a Z/2 torsion class of H_1: an integer 1-chain z with d1 z = 0, c with d2 c = 2 z, and a
  row u with u d2 = 0 (mod 2) and u . z odd. If z were a boundary d2 c', then
  u . z = (u d2) . c' would be even; so [z] is a nonzero class with 2[z] = 0;
* the complex itself: `check_complex_shape` re-derives the expected counts and checks
  every column of d1 and d2 against the move and square rules.

Census (expected values are the claims checked, not inputs to the computation):
P3: (3, 2, 0), b1 = 0. K_{1,3}: (6, 6, 0), b1 = 1, torsion-free. C4: (6, 8, 2),
rank d2 = 2 over Q and F2, b1 = 1. K4: (6, 12, 3), rank d2 = 3, b1 = 4. K5: (10, 30, 15),
rank_Q d2 = 15, rank_F2 d2 = 14, b1_Q = 6, b1_F2 = 7, b2_Q = 0, b2_F2 = 1, Euler
characteristic -5, invariant factors of d2 fourteen 1s and one 2, so
H_1(UD_2(K5); Z) = Z^6 + Z/2. The 1-skeleton Betti numbers are 0, 1, 3, 7, 21.

Recorded against the legacy reading: one legacy summary reads rank_Q d2 = 7 for K5; the
computed rank is 15 (fixture refusal:claimed_k5_rank_q_7). The legacy flag
`has_y_junction_exchange_cycle` is set from the torsion rank, so it is False on the Y
graph K_{1,3} itself; the flag name is not carried. The legacy exchange-character labels
(boson / fermion / braid phase) are a physical reading and are not carried.

Not checked: graphs with more than 8 vertices (refused by a size cap), multigraphs and
loops (refused), configuration spaces of more than two points, any statement about
particles or statistics.

Usage: python3 scripts/check_cochain_torsion_fixtures.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import combinations
from math import comb, lcm
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location(
    "cycle_balance_phi1_for_conf2", ROOT / "scripts/check_cycle_balance_phi1.py")
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)

Refusal = _cb.Refusal
snf = _cb.snf
verify_snf = _cb.verify_snf
rank_exact = _cb.rank_exact
det_exact = _cb.det_exact
mat_mul = _cb.mat_mul
mat_vec = _cb.mat_vec
vec_mat = _cb.vec_mat
dot = _cb.dot

MAX_VERTICES = 8


# ---------------------------------------------------------------- input checks
def _is_int(x):
    return type(x) is int


def validate_graph(n, edges):
    if not _is_int(n) or n < 1 or n > MAX_VERTICES:
        raise Refusal(f"vertex count {n!r} is not an int in 1..{MAX_VERTICES}")
    if not isinstance(edges, (list, tuple)):
        raise Refusal("edges: not a list")
    seen = set()
    out = []
    for e in edges:
        if not isinstance(e, (list, tuple)) or len(e) != 2:
            raise Refusal(f"edge {e!r} is not a pair")
        u, v = e
        if not (_is_int(u) and _is_int(v)):
            raise Refusal(f"edge {e!r} has a non-int endpoint")
        if not (0 <= u < n and 0 <= v < n):
            raise Refusal(f"edge {e!r} has an endpoint outside 0..{n - 1}")
        if u == v:
            raise Refusal(f"edge {e!r} is a loop")
        key = (min(u, v), max(u, v))
        if key in seen:
            raise Refusal(f"edge {e!r} is repeated")
        seen.add(key)
        out.append(key)
    return n, sorted(out)


# ---------------------------------------------------------------- builder
def build_ud2(n, edges):
    """Return (pairs, moves, squares, d1, d2) for UD_2(G)."""
    n, edges = validate_graph(n, edges)
    pairs = list(combinations(range(n), 2))
    pidx = {p: i for i, p in enumerate(pairs)}
    moves = [(z, e) for e in edges for z in range(n) if z not in e]
    midx = {m: i for i, m in enumerate(moves)}
    squares = [(e1, e2) for e1, e2 in combinations(edges, 2) if not set(e1) & set(e2)]

    def pr(a, b):
        return pidx[(min(a, b), max(a, b))]

    d1 = [[0] * len(moves) for _ in pairs]
    for j, (z, (x, y)) in enumerate(moves):
        d1[pr(x, z)][j] -= 1
        d1[pr(y, z)][j] += 1
    d2 = [[0] * len(squares) for _ in moves]
    for j, ((a1, b1), (a2, b2)) in enumerate(squares):
        d2[midx[(a2, (a1, b1))]][j] += 1
        d2[midx[(b1, (a2, b2))]][j] += 1
        d2[midx[(b2, (a1, b1))]][j] -= 1
        d2[midx[(a1, (a2, b2))]][j] -= 1
    return pairs, moves, squares, d1, d2


# ---------------------------------------------------------------- exact linear algebra
def rank_f2(M):
    rows = [sum((x & 1) << j for j, x in enumerate(r)) for r in M]
    r = 0
    width = len(M[0]) if M else 0
    for c in range(width):
        p = next((i for i in range(r, len(rows)) if rows[i] >> c & 1), None)
        if p is None:
            continue
        rows[r], rows[p] = rows[p], rows[r]
        for i in range(len(rows)):
            if i != r and rows[i] >> c & 1:
                rows[i] ^= rows[r]
        r += 1
    return r


def det_f2(M):
    """Determinant mod 2 of a square integer matrix, as 0 or 1."""
    return 1 if rank_f2(M) == len(M) else 0


def _rank(M, field):
    if not M or not M[0]:
        return 0
    return rank_exact(M) if field == "Q" else rank_f2(M)


def _rref(M, field):
    """Reduced row echelon form over Q (Fractions) or F2 (ints mod 2), with pivot columns."""
    if field == "Q":
        A = [[Fraction(x) for x in r] for r in M]
    else:
        A = [[x % 2 for x in r] for r in M]
    m, n = len(A), len(A[0])
    piv = []
    r = 0
    for c in range(n):
        p = next((i for i in range(r, m) if A[i][c] != 0), None)
        if p is None:
            continue
        A[r], A[p] = A[p], A[r]
        if field == "Q":
            pv = A[r][c]
            A[r] = [x / pv for x in A[r]]
            for i in range(m):
                if i != r and A[i][c] != 0:
                    f = A[i][c]
                    A[i] = [x - f * y for x, y in zip(A[i], A[r])]
        else:
            for i in range(m):
                if i != r and A[i][c]:
                    A[i] = [(x + y) % 2 for x, y in zip(A[i], A[r])]
        piv.append(c)
        r += 1
    return A, piv


def rank_certificate(M, field):
    """Build (rank, rows, cols, kernel, free) for M over Q or F2."""
    m, n = len(M), len(M[0])
    A, piv = _rref(M, field)
    r = len(piv)
    sub = [[M[i][c] for c in piv] for i in range(m)]
    rows = _rref([list(x) for x in zip(*sub)], field)[1] if r else []
    free = [c for c in range(n) if c not in piv]
    kernel = []
    for f in free:
        vec = [Fraction(0)] * n if field == "Q" else [0] * n
        vec[f] = Fraction(1) if field == "Q" else 1
        for i, c in enumerate(piv):
            vec[c] = -A[i][f] if field == "Q" else A[i][f] % 2
        if field == "Q":
            scale = lcm(*[x.denominator for x in vec])
            vec = [int(x * scale) for x in vec]
        kernel.append(vec)
    return {"field": field, "rank": r, "rows": rows, "cols": piv, "kernel": kernel, "free": free}


def torsion_certificates(d2, U, D, V):
    """For each invariant factor 2 of d2, return (z, c, u) from the Smith data."""
    m, n = len(d2), len(d2[0])
    Uinv = _inverse_int(U)
    certs = []
    for i in range(min(m, n)):
        if D[i][i] == 2:
            z = [Uinv[k][i] for k in range(m)]
            c = [V[k][i] for k in range(n)]
            u = list(U[i])
            certs.append({"z": z, "c": c, "u": u})
    return certs


def _inverse_int(U):
    m = len(U)
    A = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(m)]
         for i, r in enumerate(U)]
    for c in range(m):
        p = next(i for i in range(c, m) if A[i][c] != 0)
        A[c], A[p] = A[p], A[c]
        pv = A[c][c]
        A[c] = [x / pv for x in A[c]]
        for i in range(m):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [x - f * y for x, y in zip(A[i], A[c])]
    inv = [r[m:] for r in A]
    if any(x.denominator != 1 for r in inv for x in r):
        raise Refusal("U is not unimodular")
    return [[int(x) for x in r] for r in inv]


def census(n, edges):
    """Builder: the complex, ranks, Betti numbers, Smith data and certificates."""
    pairs, moves, squares, d1, d2 = build_ud2(n, edges)
    V, E, F = len(pairs), len(moves), len(squares)
    out = {"n": n, "edges": [list(e) for e in validate_graph(n, edges)[1]],
           "cells": [V, E, F], "d1": d1, "d2": d2}
    for field in ("Q", "F2"):
        r1 = _rank(d1, field) if E else 0
        r2 = _rank(d2, field) if F else 0
        out[field] = {"rank_d1": r1, "rank_d2": r2,
                      "betti": [V - r1, E - r1 - r2, F - r2]}
    out["skeleton_b1"] = E - V + out["Q"]["betti"][0]
    out["euler"] = V - E + F
    certs = {}
    if E:
        certs["d1_Q"] = rank_certificate(d1, "Q")
        certs["d1_F2"] = rank_certificate(d1, "F2")
    if F:
        certs["d2_Q"] = rank_certificate(d2, "Q")
        certs["d2_F2"] = rank_certificate(d2, "F2")
        U, D, Vm = snf(d2)
        verify_snf(d2, U, D, Vm)
        inv = [D[i][i] for i in range(min(E, F))]
        out["invariant_factors"] = inv
        out["torsion"] = [d for d in inv if d > 1]
        certs["snf"] = {"U": U, "D": D, "V": Vm}
        certs["torsion"] = torsion_certificates(d2, U, D, Vm)
    else:
        out["invariant_factors"] = []
        out["torsion"] = []
        certs["torsion"] = []
    out["certificates"] = certs
    return out


# ---------------------------------------------------------------- independent checker
def check_complex_shape(n, edges, d1, d2):
    """Check d1, d2 against the move and square rules and the expected counts."""
    n, edges = validate_graph(n, edges)
    eset = set(edges)
    V = comb(n, 2)
    E = sum(n - 2 for _ in edges)
    F = sum(1 for e1, e2 in combinations(edges, 2) if not set(e1) & set(e2))
    d1 = _cb._check_int_matrix(d1, "d1") if E else d1
    if len(d1) != V or (E and len(d1[0]) != E):
        raise Refusal("d1 has the wrong shape")
    pairs = list(combinations(range(n), 2))
    for j in range(E):
        col = [d1[i][j] for i in range(V)]
        nz = [(pairs[i], x) for i, x in enumerate(col) if x]
        if sorted(x for _, x in nz) != [-1, 1]:
            raise Refusal(f"d1 column {j} is not an oriented move")
        (p, _), (q, _) = sorted(nz, key=lambda t: t[1])
        common = set(p) & set(q)
        if len(common) != 1:
            raise Refusal(f"d1 column {j} moves both tokens")
        moved = tuple(sorted((set(p) | set(q)) - common))
        if moved not in eset:
            raise Refusal(f"d1 column {j} moves a token along a non-edge")
    if F:
        d2 = _cb._check_int_matrix(d2, "d2")
        if len(d2) != E or len(d2[0]) != F:
            raise Refusal("d2 has the wrong shape")
        if any(any(r) for r in mat_mul(d1, d2)):
            raise Refusal("d1 d2 != 0")
        for j in range(F):
            col = [d2[i][j] for i in range(E)]
            if sorted(abs(x) for x in col if x) != [1, 1, 1, 1] or sum(col) != 0:
                raise Refusal(f"d2 column {j} is not a square boundary")
    return V, E, F


def _check_rank_cert(M, cert, field):
    r = cert["rank"]
    m, n = len(M), len(M[0])
    rows, cols, kernel, free = cert["rows"], cert["cols"], cert["kernel"], cert["free"]
    if not (len(rows) == len(cols) == r and len(set(rows)) == r and len(set(cols)) == r):
        raise Refusal("rank certificate: minor indices malformed")
    if not all(_is_int(i) and 0 <= i < m for i in rows) or not all(
            _is_int(c) and 0 <= c < n for c in cols):
        raise Refusal("rank certificate: index out of range")
    if r:
        minor = [[M[i][c] for c in cols] for i in rows]
        d = det_exact(minor) if field == "Q" else det_f2(minor)
        if d == 0:
            raise Refusal(f"rank certificate: the declared minor is singular over {field}")
    if len(kernel) != n - r or len(free) != n - r or len(set(free)) != n - r:
        raise Refusal("rank certificate: wrong number of kernel vectors")
    for k in kernel:
        k = _cb._check_int_vec(k, "kernel vector", n)
        image = mat_vec(M, k)
        if any((x if field == "Q" else x % 2) for x in image):
            raise Refusal(f"rank certificate: a kernel vector is not in the kernel over {field}")
    if kernel:
        block = [[k[f] for f in free] for k in kernel]
        for a in range(len(free)):
            for b in range(len(free)):
                if a != b and (block[a][b] if field == "Q" else block[a][b] % 2):
                    raise Refusal("rank certificate: kernel block is not diagonal")
            if (block[a][a] if field == "Q" else block[a][a] % 2) == 0:
                raise Refusal("rank certificate: kernel block has a zero diagonal entry")
    return r


def _check_torsion_cert(d1, d2, cert):
    E, F = len(d2), len(d2[0])
    z = _cb._check_int_vec(cert["z"], "z", E)
    c = _cb._check_int_vec(cert["c"], "c", F)
    u = _cb._check_int_vec(cert["u"], "u", E)
    if any(mat_vec(d1, z)):
        raise Refusal("torsion certificate: z is not a cycle")
    if mat_vec(d2, c) != [2 * x for x in z]:
        raise Refusal("torsion certificate: d2 c != 2 z")
    if any(x % 2 for x in vec_mat(u, d2)):
        raise Refusal("torsion certificate: u d2 is not 0 mod 2")
    if dot(u, z) % 2 == 0:
        raise Refusal("torsion certificate: u . z is even, so [z] is not shown nonzero")


def verify_certificate(n, edges, claim, d1, d2, certs):
    """Re-check a claimed census from the matrices and certificates only."""
    V, E, F = check_complex_shape(n, edges, d1, d2)
    if list(claim["cells"]) != [V, E, F]:
        raise Refusal(f"claimed cells {claim['cells']} != {[V, E, F]}")
    ranks = {}
    for field in ("Q", "F2"):
        r1 = _check_rank_cert(d1, certs[f"d1_{field}"], field) if E else 0
        r2 = _check_rank_cert(d2, certs[f"d2_{field}"], field) if F else 0
        ranks[field] = (r1, r2)
        want = claim[field]
        if (want["rank_d1"], want["rank_d2"]) != (r1, r2):
            raise Refusal(f"claimed ranks over {field} {want['rank_d1'], want['rank_d2']} "
                          f"!= certified {(r1, r2)}")
        if want["betti"] != [V - r1, E - r1 - r2, F - r2]:
            raise Refusal(f"claimed Betti numbers over {field} do not follow from the ranks")
    if F:
        s = certs["snf"]
        verify_snf(d2, s["U"], s["D"], s["V"])
        inv = [s["D"][i][i] for i in range(min(E, F))]
        if inv != claim["invariant_factors"] or [d for d in inv if d > 1] != claim["torsion"]:
            raise Refusal("claimed invariant factors differ from the verified Smith form")
        twos = sum(1 for d in claim["torsion"] if d == 2)
        if len(certs["torsion"]) != twos:
            raise Refusal("one torsion certificate per invariant factor 2 is required")
        if any(d % 2 == 0 and d != 2 for d in claim["torsion"]):
            raise Refusal("invariant factors other than 2 are not certified here")
        for t in certs["torsion"]:
            _check_torsion_cert(d1, d2, t)
        # the F2 rank drop of d2 equals the number of even invariant factors
        if ranks["Q"][1] - ranks["F2"][1] != sum(1 for d in inv if d and d % 2 == 0):
            raise Refusal("rank drop over F2 does not match the even invariant factors")
    elif claim["torsion"]:
        raise Refusal("torsion claimed with no squares")
    return True


# ---------------------------------------------------------------- fixtures
GRAPHS = {
    "P3": (3, [(0, 1), (1, 2)]),
    "K13": (4, [(0, 1), (0, 2), (0, 3)]),
    "C4": (4, [(0, 1), (1, 2), (2, 3), (3, 0)]),
    "K4": (4, [(u, v) for u in range(4) for v in range(u + 1, 4)]),
    "K5": (5, [(u, v) for u in range(5) for v in range(u + 1, 5)]),
}

EXPECTED = {
    # cells, rank_Q d2, rank_F2 d2, b1_Q, b1_F2, torsion, skeleton b1, euler
    "P3": ([3, 2, 0], 0, 0, 0, 0, [], 0, 1),
    "K13": ([6, 6, 0], 0, 0, 1, 1, [], 1, 0),
    "C4": ([6, 8, 2], 2, 2, 1, 1, [], 3, 0),
    "K4": ([6, 12, 3], 3, 3, 4, 4, [], 7, -3),
    "K5": ([10, 30, 15], 15, 14, 6, 7, [2], 21, -5),
}


def check_expected(name, out):
    cells, rq, rf, bq, bf, tors, sk, chi = EXPECTED[name]
    got = (out["cells"], out["Q"]["rank_d2"], out["F2"]["rank_d2"], out["Q"]["betti"][1],
           out["F2"]["betti"][1], out["torsion"], out["skeleton_b1"], out["euler"])
    if got != (cells, rq, rf, bq, bf, tors, sk, chi):
        raise Refusal(f"{name}: computed {got} != expected {EXPECTED[name]}")
    if out["euler"] != sum((-1) ** i * b for i, b in enumerate(out["Q"]["betti"])):
        raise Refusal(f"{name}: Euler characteristic does not match the Q Betti numbers")


_CACHE = {}


def cached(name):
    if name not in _CACHE:
        _CACHE[name] = census(*GRAPHS[name])
    return _CACHE[name]


def _verify(name, out=None, certs=None, claim=None):
    out = out or cached(name)
    n, edges = GRAPHS[name]
    return verify_certificate(n, edges, claim or out, out["d1"], out["d2"],
                              certs or out["certificates"])


def _copy(x):
    return json.loads(json.dumps(x))


def _valid_cases():
    def graph_case(name):
        def run():
            out = cached(name)
            check_expected(name, out)
            _verify(name)
            return {k: out[k] for k in ("cells", "skeleton_b1", "euler", "torsion")} | {
                "b_Q": out["Q"]["betti"], "b_F2": out["F2"]["betti"],
                "rank_d2": [out["Q"]["rank_d2"], out["F2"]["rank_d2"]]}
        return run

    def k5_h1():
        out = cached("K5")
        free_rank = out["Q"]["betti"][1]
        if (free_rank, out["torsion"]) != (6, [2]):
            raise Refusal("K5: H_1 is not Z^6 + Z/2")
        if out["invariant_factors"] != [1] * 14 + [2]:
            raise Refusal("K5: invariant factors are not fourteen 1s and one 2")
        if (out["Q"]["betti"][2], out["F2"]["betti"][2]) != (0, 1):
            raise Refusal("K5: H_2 is not 0 over Q and F2 over F2")
        return "H_1(UD_2(K5); Z) = Z^6 + Z/2, H_2 = 0 over Q, F2 over F2"

    cases = [(f"valid:{name}", graph_case(name)) for name in GRAPHS]
    cases.append(("valid:k5_h1_z6_plus_z2", k5_h1))
    return cases


def _refusal_cases():
    def loop():
        census(3, [(0, 0), (1, 2)])

    def repeated():
        census(3, [(0, 1), (1, 0)])

    def out_of_range():
        census(3, [(0, 3)])

    def too_big():
        census(9, [(0, 1)])

    def float_vertex():
        census(3, [(0, 1.0)])

    def bool_count():
        census(True, [])

    def forged_torsion_z():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["torsion"][0]["z"][0] += 1
        _verify("K5", certs=certs)

    def forged_torsion_c():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["torsion"][0]["c"] = [0] * len(certs["torsion"][0]["c"])
        _verify("K5", certs=certs)

    def forged_torsion_u():
        out = cached("K5")
        certs = _copy(out["certificates"])
        u = certs["torsion"][0]["u"]
        certs["torsion"][0]["u"] = [x + (1 if i == 0 else 0) for i, x in enumerate(u)]
        _verify("K5", certs=certs)

    def torsion_cert_missing():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["torsion"] = []
        _verify("K5", certs=certs)

    def claimed_rank_q_7():
        out = cached("K5")
        claim = _copy({k: out[k] for k in ("cells", "Q", "F2", "invariant_factors", "torsion")})
        claim["Q"]["rank_d2"] = 7
        claim["Q"]["betti"] = [1, 14, 8]
        _verify("K5", claim=claim)

    def claimed_rank_f2_15():
        out = cached("K5")
        claim = _copy({k: out[k] for k in ("cells", "Q", "F2", "invariant_factors", "torsion")})
        claim["F2"]["rank_d2"] = 15
        claim["F2"]["betti"] = [1, 6, 0]
        _verify("K5", claim=claim)

    def forged_rank_minor():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["d2_F2"]["rank"] = 15
        certs["d2_F2"]["rows"] = list(range(15))
        certs["d2_F2"]["cols"] = list(range(15))
        certs["d2_F2"]["kernel"] = []
        certs["d2_F2"]["free"] = []
        claim = _copy({k: out[k] for k in ("cells", "Q", "F2", "invariant_factors", "torsion")})
        claim["F2"]["rank_d2"] = 15
        claim["F2"]["betti"] = [1, 6, 0]
        _verify("K5", certs=certs, claim=claim)

    def forged_kernel_vector():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["d2_F2"]["kernel"][0][certs["d2_F2"]["cols"][0]] += 1
        _verify("K5", certs=certs)

    def forged_snf():
        out = cached("K5")
        certs = _copy(out["certificates"])
        certs["snf"]["D"][14][14] = 4
        _verify("K5", certs=certs)

    def claimed_torsion_free_k5():
        out = cached("K5")
        claim = _copy({k: out[k] for k in ("cells", "Q", "F2", "invariant_factors", "torsion")})
        claim["torsion"] = []
        claim["invariant_factors"] = [1] * 15
        _verify("K5", claim=claim)

    def tampered_square():
        out = cached("C4")
        d2 = _copy(out["d2"])
        d2[0][0] = -d2[0][0]
        n, edges = GRAPHS["C4"]
        check_complex_shape(n, edges, out["d1"], d2)

    def tampered_move():
        out = cached("C4")
        d1 = _copy(out["d1"])
        col = [d1[i][0] for i in range(len(d1))]
        i = col.index(1)
        d1[i][0] = 0
        d1[(i + 1) % len(d1)][0] += 1
        n, edges = GRAPHS["C4"]
        check_complex_shape(n, edges, d1, out["d2"])

    names = [("refusal:loop", loop), ("refusal:repeated_edge", repeated),
             ("refusal:endpoint_out_of_range", out_of_range), ("refusal:size_cap", too_big),
             ("refusal:float_endpoint", float_vertex), ("refusal:bool_vertex_count", bool_count),
             ("refusal:forged_torsion_cycle", forged_torsion_z),
             ("refusal:forged_torsion_preimage", forged_torsion_c),
             ("refusal:forged_torsion_cocycle", forged_torsion_u),
             ("refusal:missing_torsion_certificate", torsion_cert_missing),
             ("refusal:claimed_k5_rank_q_7", claimed_rank_q_7),
             ("refusal:claimed_k5_rank_f2_15", claimed_rank_f2_15),
             ("refusal:forged_rank_minor", forged_rank_minor),
             ("refusal:forged_kernel_vector", forged_kernel_vector),
             ("refusal:forged_smith_form", forged_snf),
             ("refusal:claimed_k5_torsion_free", claimed_torsion_free_k5),
             ("refusal:tampered_square_boundary", tampered_square),
             ("refusal:tampered_move_column", tampered_move)]
    return names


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
              f"({na} valid accepted, {nr} adversarial refused) "
              f"FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
