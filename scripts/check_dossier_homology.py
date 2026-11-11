#!/usr/bin/env python3
"""Exact finite check: rational Betti numbers, integer Smith normal forms and integer chain
homology of the eight PFP demo dossiers, as a falsifier of their declared Betti numbers.

Data. The eight original dossiers of PFP demos 5, 6, 7 and 9, each a sequence of supplied
integer cochain matrices d_k : C^k -> C^{k+1} (one row per (k+1)-cell, one column per
k-cell) with its declared Betti numbers, transcribed below from the run_v4 request of the
source (the first eight cases; the four control cases are rebuilt here as refusal
controls). The transcription is bound by a SHA-256 digest of its canonical JSON.

What is recomputed (integers and Fractions only):
 1. The boundary law d_{k+1} d_k = 0 on every consecutive pair, before anything else.
 2. Ranks over Q by fraction elimination, rational Betti numbers
    b_k = dim C^k - rank d_{k-1} - rank d_k, and the comparison with the declared numbers:
    four mismatches, Demo 5 planar b1 2 against 0, Demo 5 Kagome b1 4 against 0, and the
    Demo 9 claimed 4-manifold b2 2 against 1 and b3 0 against 2 (computed 1,0,1,2,1).
 3. Integer chain homology. The chain boundaries are the transposes, del_{k+1} = d_k^T :
    C_{k+1} -> C_k. A Smith normal form U A V = D (U, V integer with determinant +1 or -1,
    D diagonal with positive invariant factors, each dividing the next) is computed for every
    one of the 22 boundary matrices, and the certificate is replayed separately (product,
    determinants, shape, positivity, divisibility). Free ranks and torsion follow; the only
    torsion is in the Demo 7 torsion carrier (dimensions 4, 6, 4, 1): free ranks 1, 0, 0, 0
    and chain H2 = Z/2. This is integer CHAIN homology H_2, not cohomology: integer
    cohomology carries the same Z/2 in degree 3 (the UCT degree shift).
 4. Homology with coefficients mod 2 from ranks over GF(2), and its agreement degree by degree
    with the UCT count free_k + e_k + e_{k-1} (e_k the number of even
    invariant factors of del_{k+1}); for the torsion carrier the mod-2 dimensions are
    1, 0, 1, 1.
 5. The rational rank equals the number of nonzero invariant factors for every matrix.

Refusal controls (each must be refused with its code): a nonzero consecutive product
(R_NONZERO_BOUNDARY); a float entry (R_NOT_EXACT); a fractional coefficient (R_NOT_INTEGER);
a ragged matrix (R_RAGGED); a dropped degree (R_DIMENSION); a changed transcription
(R_DATA_DIGEST); a declared b0 = 999 (R_BETTI_MISMATCH); Smith certificate controls: a
singular basis (R_CERT_NOT_UNIMODULAR), a damaged diagonal (R_CERT_PRODUCT), a non-diagonal D
(R_CERT_NOT_DIAGONAL), invariant factors out of divisibility order (R_CERT_DIVISIBILITY), the
hollow-tetrahedron certificate presented for the fused-tetrahedra matrix (R_CERT_SHAPE).

Source: PFP at revision 8050c66900899771766f33e8f5fdd200b7dd9120, paths
papers/pfp/011_recreated_demos_and_proposal_fidelity_evidence/docs/native_dossier_homology/
README.md and run_v4/request.json, run_v4/result.json (rational ranks from the native Rust
RationalMatrix.rank there; recomputed here), and docs/native_dossier_integral/scope.md and
run_v3/result.json (integer Smith certificates and the chain-H2 label; recomputed here). The
source binds the dossiers to the demos at revision 526ffd1748941f1781c0ff584b7033b29088b405.

Admissions: the supplied matrices are taken as given (no geometric presentation is checked);
transposed cochain maps are read as chain boundaries; coefficients Q, Z and GF(2) only.

A pass shows: for these 8 supplied matrix sequences, the boundary law, the ranks and Betti
numbers, the four declared-number mismatches, the 22 replayed Smith certificates, chain
H2 = Z/2 for the torsion carrier, the mod-2 dimensions and every refusal. A pass does not
show: anything about a manifold, an intersection form, a cup product, the LP objectives of
the demos, or any complex other than these matrices. Omega attachment: DAG node TFQ-0549
(WdpBatch2.lean, RP^2 integral torsion); DER-55 (HigherSimplicialCohomology.lean, hollow
tetrahedron and pentachoron) is context only, not discharged.

AuthorityEffect: None; finite integer check.
"""
from __future__ import annotations

import copy
import hashlib
import json
import sys
from fractions import Fraction

LABEL = "FINITE_COMPUTATION"
SOURCE = "PFP@8050c66900899771766f33e8f5fdd200b7dd9120"

# (case id, claim location in the dossier, declared Betti numbers, cochain matrices d_0, d_1, ...)
DOSSIERS = (
    ('demo_5/dossier_1_planar_triangular_b1_2', 'homology', {"b0": 1, "b1": 2}, [
        [
            [-1,1,0,0], [0,-1,1,0], [1,0,-1,0], [0,-1,0,1], [0,0,1,-1],
        ],
        [
            [1,1,1,0,0], [0,-1,0,1,1],
        ],
    ]),
    ('demo_5/dossier_2_kagome_lattice_b1_4', 'homology', {"b0": 1, "b1": 4}, [
        [
            [-1,1,0,0,0,0], [0,-1,1,0,0,0], [1,0,-1,0,0,0], [0,0,-1,1,0,0], [0,0,0,-1,1,0],
            [0,0,1,0,-1,0], [0,0,0,0,-1,1], [1,0,0,0,0,-1], [-1,0,0,0,1,0],
        ],
        [
            [1,1,1,0,0,0,0,0,0], [0,0,0,1,1,1,0,0,0], [0,0,0,0,0,0,1,1,1], [0,0,-1,0,0,-1,0,0,-1],
        ],
    ]),
    ('demo_6/dossier_1_hollow_tetrahedron_b2_1', 'homology', {"b0": 1, "b1": 0, "b2": 1}, [
        [
            [-1,1,0,0], [-1,0,1,0], [-1,0,0,1], [0,-1,1,0], [0,-1,0,1], [0,0,-1,1],
        ],
        [
            [1,-1,0,1,0,0], [1,0,-1,0,1,0], [0,1,-1,0,0,1], [0,0,0,1,-1,1],
        ],
    ]),
    ('demo_6/dossier_2_fused_tetrahedra_b2_2', 'homology', {"b0": 1, "b1": 0, "b2": 2}, [
        [
            [-1,1,0,0,0], [-1,0,1,0,0], [-1,0,0,1,0], [-1,0,0,0,1], [0,-1,1,0,0], [0,-1,0,1,0],
            [0,-1,0,0,1], [0,0,-1,1,0], [0,0,-1,0,1],
        ],
        [
            [1,-1,0,0,1,0,0,0,0], [1,0,-1,0,0,1,0,0,0], [0,1,-1,0,0,0,0,1,0],
            [0,0,0,0,1,-1,0,1,0], [1,0,0,-1,0,0,1,0,0], [0,1,0,-1,0,0,0,0,1],
            [0,0,0,0,1,0,-1,0,1],
        ],
    ]),
    ('demo_7/dossier_1_hollow_4simplex_b3_1', 'homology', {"b0": 1, "b1": 0, "b2": 0, "b3": 1}, [
        [
            [-1,1,0,0,0], [-1,0,1,0,0], [-1,0,0,1,0], [-1,0,0,0,1], [0,-1,1,0,0], [0,-1,0,1,0],
            [0,-1,0,0,1], [0,0,-1,1,0], [0,0,-1,0,1], [0,0,0,-1,1],
        ],
        [
            [1,-1,0,0,1,0,0,0,0,0], [1,0,-1,0,0,1,0,0,0,0], [1,0,0,-1,0,0,1,0,0,0],
            [0,1,-1,0,0,0,0,1,0,0], [0,1,0,-1,0,0,0,0,1,0], [0,0,1,-1,0,0,0,0,0,1],
            [0,0,0,0,1,-1,0,1,0,0], [0,0,0,0,1,0,-1,0,1,0], [0,0,0,0,0,1,-1,0,0,1],
            [0,0,0,0,0,0,0,1,-1,1],
        ],
        [
            [0,0,0,0,0,0,-1,1,-1,1], [0,0,0,-1,1,-1,0,0,0,1], [0,-1,1,0,0,-1,0,0,1,0],
            [-1,0,1,0,-1,0,0,1,0,0], [-1,1,0,-1,0,0,1,0,0,0],
        ],
    ]),
    ('demo_7/dossier_2_torsion_bianchi_complex', 'homology', {"b0": 1, "b1": 0, "b2": 0, "b3": 0}, [
        [
            [-1,1,0,0], [-1,0,1,0], [-1,0,0,1], [0,-1,1,0], [0,-1,0,1], [0,0,-1,1],
        ],
        [
            [0,0,0,1,-1,1], [0,1,-1,0,0,1], [1,0,-1,0,1,0], [1,-1,0,1,0,0],
        ],
        [
            [2,-2,2,-2],
        ],
    ]),
    ('demo_9/dossier_1_hollow_5simplex_b4_1', 'homology', {"b0": 1, "b1": 0, "b2": 0, "b3": 0, "b4": 1}, [
        [
            [-1,1,0,0,0,0], [-1,0,1,0,0,0], [-1,0,0,1,0,0], [-1,0,0,0,1,0], [-1,0,0,0,0,1],
            [0,-1,1,0,0,0], [0,-1,0,1,0,0], [0,-1,0,0,1,0], [0,-1,0,0,0,1], [0,0,-1,1,0,0],
            [0,0,-1,0,1,0], [0,0,-1,0,0,1], [0,0,0,-1,1,0], [0,0,0,-1,0,1], [0,0,0,0,-1,1],
        ],
        [
            [1,-1,0,0,0,1,0,0,0,0,0,0,0,0,0], [1,0,-1,0,0,0,1,0,0,0,0,0,0,0,0],
            [1,0,0,-1,0,0,0,1,0,0,0,0,0,0,0], [1,0,0,0,-1,0,0,0,1,0,0,0,0,0,0],
            [0,1,-1,0,0,0,0,0,0,1,0,0,0,0,0], [0,1,0,-1,0,0,0,0,0,0,1,0,0,0,0],
            [0,1,0,0,-1,0,0,0,0,0,0,1,0,0,0], [0,0,1,-1,0,0,0,0,0,0,0,0,1,0,0],
            [0,0,1,0,-1,0,0,0,0,0,0,0,0,1,0], [0,0,0,1,-1,0,0,0,0,0,0,0,0,0,1],
            [0,0,0,0,0,1,-1,0,0,1,0,0,0,0,0], [0,0,0,0,0,1,0,-1,0,0,1,0,0,0,0],
            [0,0,0,0,0,1,0,0,-1,0,0,1,0,0,0], [0,0,0,0,0,0,1,-1,0,0,0,0,1,0,0],
            [0,0,0,0,0,0,1,0,-1,0,0,0,0,1,0], [0,0,0,0,0,0,0,1,-1,0,0,0,0,0,1],
            [0,0,0,0,0,0,0,0,0,1,-1,0,1,0,0], [0,0,0,0,0,0,0,0,0,1,0,-1,0,1,0],
            [0,0,0,0,0,0,0,0,0,0,1,-1,0,0,1], [0,0,0,0,0,0,0,0,0,0,0,0,1,-1,1],
        ],
        [
            [-1,1,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0,0],
            [-1,0,1,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0,0],
            [-1,0,0,1,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0,0],
            [0,-1,1,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0,0],
            [0,-1,0,1,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0,0],
            [0,0,-1,1,0,0,0,0,0,-1,0,0,0,0,0,1,0,0,0,0],
            [0,0,0,0,-1,1,0,-1,0,0,0,0,0,0,0,0,1,0,0,0],
            [0,0,0,0,-1,0,1,0,-1,0,0,0,0,0,0,0,0,1,0,0],
            [0,0,0,0,0,-1,1,0,0,-1,0,0,0,0,0,0,0,0,1,0],
            [0,0,0,0,0,0,0,-1,1,-1,0,0,0,0,0,0,0,0,0,1],
            [0,0,0,0,0,0,0,0,0,0,-1,1,0,-1,0,0,1,0,0,0],
            [0,0,0,0,0,0,0,0,0,0,-1,0,1,0,-1,0,0,1,0,0],
            [0,0,0,0,0,0,0,0,0,0,0,-1,1,0,0,-1,0,0,1,0],
            [0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,0,0,0,1],
            [0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,-1,1,-1,1],
        ],
        [
            [1,-1,0,1,0,0,-1,0,0,0,1,0,0,0,0], [1,0,-1,0,1,0,0,-1,0,0,0,1,0,0,0],
            [0,1,-1,0,0,1,0,0,-1,0,0,0,1,0,0], [0,0,0,1,-1,1,0,0,0,-1,0,0,0,1,0],
            [0,0,0,0,0,0,1,-1,1,-1,0,0,0,0,1], [0,0,0,0,0,0,0,0,0,0,1,-1,1,-1,1],
        ],
    ]),
    ('demo_9/dossier_2_pontryagin_chern_4manifold', 'topology.betti_numbers', {"b0": 1, "b1": 0, "b2": 2, "b3": 0, "b4": 1}, [
        [
            [-1,1,0,0], [0,-1,1,0], [0,0,-1,1], [1,0,0,-1],
        ],
        [
            [1,1,1,1], [-1,-1,-1,-1],
        ],
        [
            [0,0], [0,0],
        ],
        [
            [0,0],
        ],
    ]),
)
DATA_SHA256 = "ffcb27e300a0c2a3c10131d6fc394f9a75e64a7729e2430f77093e0789bab001"


class Refusal(Exception):
    def __init__(self, code: str, detail: str = "") -> None:
        Exception.__init__(self, code + (": " + detail if detail else ""))
        self.code = code


def require(cond: bool, code: str, detail: str = "") -> None:
    if not cond:
        raise Refusal(code, detail)


def data_digest(dossiers) -> str:
    canon = json.dumps([[c, s, b, m] for c, s, b, m in dossiers], sort_keys=True,
                       separators=(",", ":"))
    return hashlib.sha256(canon.encode("utf-8")).hexdigest()


# ------------------------------------------------------------------ admission
def admit(mats):
    """Integer matrices with consistent dimensions; returns the cell dimensions."""
    require(isinstance(mats, list) and mats, "R_SCHEMA")
    out = []
    for m in mats:
        require(isinstance(m, list) and m and all(isinstance(r, list) for r in m), "R_SCHEMA")
        require(len({len(r) for r in m}) == 1, "R_RAGGED")
        for r in m:
            for x in r:
                require(not isinstance(x, float), "R_NOT_EXACT", repr(x))
                require(type(x) is int, "R_NOT_INTEGER", repr(x))
        out.append(m)
    dims = [len(out[0][0])]
    for k, m in enumerate(out):
        require(len(m[0]) == dims[-1], "R_DIMENSION", "d_%d has %d columns, C^%d has %d cells"
                % (k, len(m[0]), k, dims[-1]))
        dims.append(len(m))
    for k in range(len(out) - 1):
        prod = matmul(out[k + 1], out[k])
        require(all(x == 0 for r in prod for x in r), "R_NONZERO_BOUNDARY", "d_%d d_%d" % (k + 1, k))
    return dims


def matmul(a, b):
    return [[sum(a[i][t] * b[t][j] for t in range(len(b))) for j in range(len(b[0]))]
            for i in range(len(a))]


def transpose(a):
    return [list(r) for r in zip(*a)]


# ------------------------------------------------------------------ ranks
def rank_q(m) -> int:
    rows = [[Fraction(x) for x in r] for r in m]
    rank, cols = 0, len(rows[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c] != 0), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][c] != 0:
                f = rows[i][c] / rows[rank][c]
                rows[i] = [a - f * b for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


def rank_mod2(m) -> int:
    rows = [[x % 2 for x in r] for r in m]
    rank, cols = 0, len(rows[0]) if rows else 0
    for c in range(cols):
        piv = next((i for i in range(rank, len(rows)) if rows[i][c]), None)
        if piv is None:
            continue
        rows[rank], rows[piv] = rows[piv], rows[rank]
        for i in range(len(rows)):
            if i != rank and rows[i][c]:
                rows[i] = [(a + b) % 2 for a, b in zip(rows[i], rows[rank])]
        rank += 1
    return rank


# ------------------------------------------------------------------ Smith normal form
def identity(n):
    return [[1 if i == j else 0 for j in range(n)] for i in range(n)]


def smith(a):
    """Return (U, D, V) with U a V = D, U and V unimodular, D in Smith form."""
    m, n = len(a), len(a[0])
    d = [list(r) for r in a]
    u, v = identity(m), identity(n)

    def swap_rows(i, j):
        d[i], d[j] = d[j], d[i]
        u[i], u[j] = u[j], u[i]

    def swap_cols(i, j):
        for r in d:
            r[i], r[j] = r[j], r[i]
        for r in v:
            r[i], r[j] = r[j], r[i]

    def add_row(src, dst, k):     # row dst += k * row src
        d[dst] = [x + k * y for x, y in zip(d[dst], d[src])]
        u[dst] = [x + k * y for x, y in zip(u[dst], u[src])]

    def add_col(src, dst, k):     # col dst += k * col src
        for r in d:
            r[dst] += k * r[src]
        for r in v:
            r[dst] += k * r[src]

    t = 0
    while t < min(m, n):
        nz = [(abs(d[i][j]), i, j) for i in range(t, m) for j in range(t, n) if d[i][j] != 0]
        if not nz:
            break
        _, i, j = min(nz)
        swap_rows(t, i)
        swap_cols(t, j)
        while True:
            done = True
            for i in range(t + 1, m):
                if d[i][t]:
                    q = d[i][t] // d[t][t]
                    add_row(t, i, -q)
                    if d[i][t]:
                        swap_rows(t, i)
                        done = False
            for j in range(t + 1, n):
                if d[t][j]:
                    q = d[t][j] // d[t][t]
                    add_col(t, j, -q)
                    if d[t][j]:
                        swap_cols(t, j)
                        done = False
            if not done:
                continue
            bad = next(((i, j) for i in range(t + 1, m) for j in range(t + 1, n)
                        if d[i][j] % d[t][t]), None)
            if bad is None:
                break
            add_row(bad[0], t, 1)
        if d[t][t] < 0:
            d[t] = [-x for x in d[t]]
            u[t] = [-x for x in u[t]]
        t += 1
    return u, d, v


def det_int(a) -> Fraction:
    rows = [[Fraction(x) for x in r] for r in a]
    n, out = len(rows), Fraction(1)
    for c in range(n):
        piv = next((r for r in range(c, n) if rows[r][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            rows[c], rows[piv] = rows[piv], rows[c]
            out = -out
        out *= rows[c][c]
        for r in range(c + 1, n):
            f = rows[r][c] / rows[c][c]
            rows[r] = [x - f * y for x, y in zip(rows[r], rows[c])]
    return out


def check_certificate(a, u, d, v):
    """Replay U A V = D without recomputing the Smith form; return the invariant factors."""
    m, n = len(a), len(a[0])
    require(len(u) == m and all(len(r) == m for r in u) and len(v) == n
            and all(len(r) == n for r in v) and len(d) == m and all(len(r) == n for r in d),
            "R_CERT_SHAPE")
    require(abs(det_int(u)) == 1 and abs(det_int(v)) == 1, "R_CERT_NOT_UNIMODULAR")
    require(matmul(matmul(u, a), v) == d, "R_CERT_PRODUCT")
    require(all(d[i][j] == 0 for i in range(m) for j in range(n) if i != j), "R_CERT_NOT_DIAGONAL")
    diag = [d[i][i] for i in range(min(m, n))]
    inv = [x for x in diag if x != 0]
    require(all(x > 0 for x in inv) and diag[:len(inv)] == inv, "R_CERT_DIVISIBILITY")
    require(all(inv[i + 1] % inv[i] == 0 for i in range(len(inv) - 1)), "R_CERT_DIVISIBILITY")
    return inv


# ------------------------------------------------------------------ homology
def analyse(case):
    cid, src, claims, mats = case
    dims = admit(mats)
    top = len(dims) - 1
    rq = [rank_q(m) for m in mats]
    r2 = [rank_mod2(m) for m in mats]

    def rk(r, k):
        return r[k] if 0 <= k < len(r) else 0

    betti = [dims[k] - rk(rq, k - 1) - rk(rq, k) for k in range(top + 1)]
    mod2 = [dims[k] - rk(r2, k - 1) - rk(r2, k) for k in range(top + 1)]
    invariants, certificates = [], 0
    for m in mats:
        boundary = transpose(m)              # del_{k+1} = d_k^T : C_{k+1} -> C_k
        u, d, v = smith(boundary)
        invariants.append(check_certificate(boundary, u, d, v))
        certificates += 1
    rank_agrees = all(len(inv) == r for inv, r in zip(invariants, rq))
    torsion = [[x for x in (invariants[k] if k < len(invariants) else []) if x > 1]
               for k in range(top + 1)]          # torsion of H_k from del_{k+1}
    free = [dims[k] - rk(rq, k - 1) - rk(rq, k) for k in range(top + 1)]
    even = [sum(1 for x in t if x % 2 == 0) for t in torsion]
    uct = [free[k] + even[k] + (even[k - 1] if k > 0 else 0) for k in range(top + 1)]
    mismatches = []
    for key, declared in sorted(claims.items()):
        k = int(key[1:])
        actual = betti[k] if k <= top else 0
        if declared != actual:
            mismatches.append({"degree": k, "declared": declared, "computed": actual})
    return {"case": cid, "claim_source": src, "dimensions": dims, "ranks_q": rq,
            "betti_q": betti, "free_ranks": free,
            "chain_torsion": {"H%d" % k: t for k, t in enumerate(torsion) if t},
            "mod2": mod2, "uct_agrees": mod2 == uct, "rank_equals_snf_rank": rank_agrees,
            "certificates": certificates, "declared_mismatches": mismatches}


def assert_claims(case):
    res = analyse(case)
    require(not res["declared_mismatches"], "R_BETTI_MISMATCH", json.dumps(res["declared_mismatches"]))
    return res


def compute(dossiers=DOSSIERS):
    require(data_digest(dossiers) == DATA_SHA256, "R_DATA_DIGEST")
    return [analyse(c) for c in dossiers]


# ------------------------------------------------------------------ refusal controls
def refusal_controls():
    rows = []

    def attempt(name, code, fn):
        try:
            fn()
            rows.append((name, code, None))
        except Refusal as r:
            rows.append((name, code, r.code))

    hollow = copy.deepcopy(DOSSIERS[2])
    fused = copy.deepcopy(DOSSIERS[3])
    bad = copy.deepcopy(hollow)
    bad[3][1][0][0] += 1
    attempt("nonzero_boundary_product", "R_NONZERO_BOUNDARY", lambda: analyse(bad))
    bad = copy.deepcopy(hollow)
    bad[3][0][0][0] = -1.0
    attempt("float_entry", "R_NOT_EXACT", lambda: analyse(bad))
    bad = copy.deepcopy(hollow)
    bad[3][0][0][0] = Fraction(1, 2)
    attempt("fractional_coefficient", "R_NOT_INTEGER", lambda: analyse(bad))
    bad = copy.deepcopy(hollow)
    bad[3][0][2] = bad[3][0][2][:-1]
    attempt("ragged_matrix", "R_RAGGED", lambda: analyse(bad))
    bad = copy.deepcopy(DOSSIERS[7])
    del bad[3][1]
    attempt("dropped_degree", "R_DIMENSION", lambda: analyse(bad))
    changed = copy.deepcopy(list(DOSSIERS))
    changed[5][3][2][0][0] = -changed[5][3][2][0][0]
    attempt("changed_transcription", "R_DATA_DIGEST", lambda: compute(tuple(changed)))
    bad = copy.deepcopy(hollow)
    bad[2]["b0"] = 999
    attempt("false_betti_claim", "R_BETTI_MISMATCH", lambda: assert_claims(bad))
    attempt("hollow_tetrahedron_claims_accepted", None, lambda: assert_claims(hollow))

    a = transpose(hollow[3][0])
    u, d, v = smith(a)
    sing = copy.deepcopy(u)
    sing[0] = [0] * len(sing[0])
    attempt("cert_singular_basis", "R_CERT_NOT_UNIMODULAR", lambda: check_certificate(a, sing, d, v))
    dmg = copy.deepcopy(d)
    dmg[0][0] += 1
    attempt("cert_damaged_diagonal", "R_CERT_PRODUCT", lambda: check_certificate(a, u, dmg, v))
    b = [[1, 1], [0, 1]]
    attempt("cert_not_diagonal", "R_CERT_NOT_DIAGONAL",
            lambda: check_certificate(b, identity(2), b, identity(2)))
    c = [[2, 0], [0, 3]]
    attempt("cert_divisibility_order", "R_CERT_DIVISIBILITY",
            lambda: check_certificate(c, identity(2), c, identity(2)))
    other = transpose(fused[3][0])
    attempt("cert_for_other_carrier", "R_CERT_SHAPE", lambda: check_certificate(other, u, d, v))
    return rows


EXPECTED = {
    "betti_q": [[1, 0, 0], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 0, 1], [1, 0, 0, 0],
                [1, 0, 0, 0, 1], [1, 0, 1, 2, 1]],
    "dimensions": [[4, 5, 2], [6, 9, 4], [4, 6, 4], [5, 9, 7], [5, 10, 10, 5], [4, 6, 4, 1],
                   [6, 15, 20, 15, 6], [4, 4, 2, 2, 1]],
    "ranks_q": [[3, 2], [5, 4], [3, 3], [4, 5], [4, 6, 4], [3, 3, 1], [5, 10, 10, 5],
                [3, 1, 0, 0]],
    "mod2": [[1, 0, 0], [1, 0, 0], [1, 0, 1], [1, 0, 2], [1, 0, 0, 1], [1, 0, 1, 1],
             [1, 0, 0, 0, 1], [1, 0, 1, 2, 1]],
    "chain_torsion": [{}, {}, {}, {}, {}, {"H2": [2]}, {}, {}],
    "declared_mismatches": [
        [{"degree": 1, "declared": 2, "computed": 0}],
        [{"degree": 1, "declared": 4, "computed": 0}],
        [], [], [], [], [],
        [{"degree": 2, "declared": 2, "computed": 1}, {"degree": 3, "declared": 0, "computed": 2}],
    ],
    "certificates_total": 22,
    "mismatch_total": 4,
    "refusals_refused": 12,
}


def run_checks(expected=EXPECTED, dossiers=DOSSIERS):
    mism = []
    try:
        res = compute(dossiers)
    except Refusal as r:
        return {"ok": False, "mismatches": [{"count": "compute", "got": r.code, "expected": None}],
                "label": LABEL, "source": SOURCE, "results": {}}
    for key in ("betti_q", "dimensions", "ranks_q", "mod2", "chain_torsion", "declared_mismatches"):
        got = [r[key] for r in res]
        if got != expected[key]:
            mism.append({"count": key, "got": got, "expected": expected[key]})
    total = sum(r["certificates"] for r in res)
    if total != expected["certificates_total"]:
        mism.append({"count": "certificates_total", "got": total, "expected": expected["certificates_total"]})
    mt = sum(len(r["declared_mismatches"]) for r in res)
    if mt != expected["mismatch_total"]:
        mism.append({"count": "mismatch_total", "got": mt, "expected": expected["mismatch_total"]})
    for r in res:
        if not (r["uct_agrees"] and r["rank_equals_snf_rank"]):
            mism.append({"count": "consistency:" + r["case"], "got": False, "expected": True})
    rows = refusal_controls()
    refused = 0
    for name, code, raised in rows:
        if raised != code:
            mism.append({"count": "refusal:" + name, "got": raised, "expected": code})
        elif code is not None:
            refused += 1
    if refused != expected["refusals_refused"]:
        mism.append({"count": "refusals_refused", "got": refused, "expected": expected["refusals_refused"]})
    return {"ok": not mism, "mismatches": mism, "label": LABEL, "source": SOURCE,
            "results": {"dossiers": res,
                        "refusals": [{"name": n, "expected": c, "raised": r} for n, c, r in rows]}}


def main(argv=None):
    r = run_checks()
    print(json.dumps(r, sort_keys=True))
    print("PASS" if r["ok"] else "FAIL")
    return 0 if r["ok"] else 1


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
