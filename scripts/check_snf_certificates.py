#!/usr/bin/env python3
"""Exact checks of Smith certificates with supplied inverses, rational rank certificates,
integral homology with torsion, the mod-2 coefficient-change identity (UCT), the mod-2
Bockstein, flat Z/n class counts, and observer soundness by rank. Every figure is
FINITE_COMPUTATION.

Sources (read-only references; statements reconstructed, nothing copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/rust/src/linear_algebra/smith_form.rs
  (checked U A V = D; the 2 x 3 ternary grid against determinantal divisors; fixtures
  diag(2,3), [[2,4],[6,8]]), code/python/src/linear_algebra/smith_form.py,
  code/rust/src/homology/rank_certificate.rs (M = U V, L U = I_r, V R = I_r),
  code/rust/src/holonomy/gauge_fixing.rs (flat_cyclic_gauge_classes).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120: code/rust/core_homology/src/
  integral_chain_complex.rs, f2_cohomology.rs, exact_betti.rs, smith_normal_form.rs;
  code/rust/tests/core_homology/f2_cohomology_tests.rs (complexes, F2 tables, UCT, Bockstein,
  even weight, torsor); code/rust/core_holonomy/src/gauge_fixing.rs and
  code/rust/tests/core_holonomy/gauge_fixing_tests.rs (flat Z/n classes against gauge-orbit
  enumeration); code/rust/core_local_green_global_red_lggr/src/lggr_v.rs (observer soundness).

Reused, not rewritten: `snf`, `verify_snf`, `rank_exact`, `solve_exact`, the matrix helpers,
`verify_cocycle_witness` and `Refusal` of scripts/check_cycle_balance_phi1.py. New here:
unimodularity by supplied integer inverses (L U = I, V R = I) in place of the determinant,
the cokernel criterion read from a certificate, rank certificates over Q, a GF(2) rank, and
the census checks below.

The Lean counterpart is lean4/WitnessedDifference/SmithCertificate.lean: the certificate
predicate, the cokernel criterion, the cocycle witness, the Bockstein shift, and decided
instances. The general count n^(z - r) * prod gcd(d_i, n), the UCT identity, the
determinantal-divisor oracle and the observer-soundness check are carried here only, as
finite computations; they are not Lean statements.

The Euler identity sum (-1)^k n_k = sum (-1)^k b_k follows from rank-nullity alone; the case
`euler:not_evidence` shows a wrong Betti vector passing it, so it is never used as a check.

Usage: python3 scripts/check_snf_certificates.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import combinations, product
from math import gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location("cycle_balance_phi1_for_snf",
                                               ROOT / "scripts/check_cycle_balance_phi1.py")
cb = importlib.util.module_from_spec(_spec)
sys.modules.setdefault("cycle_balance_phi1_for_snf", cb)
_spec.loader.exec_module(cb)

Refusal = cb.Refusal
snf, verify_snf, mat_mul, mat_vec, vec_mat, dot = cb.snf, cb.verify_snf, cb.mat_mul, cb.mat_vec, cb.vec_mat, cb.dot
rank_exact, solve_exact = cb.rank_exact, cb.solve_exact


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------- inverses and certificates
def inverse_exact(M):
    """Inverse over Q by Gauss-Jordan; Refusal when M is not square or singular."""
    n = len(M)
    if any(len(r) != n for r in M):
        raise Refusal("inverse: not square")
    X = [[Fraction(x) for x in r] + [Fraction(int(i == j)) for j in range(n)] for i, r in enumerate(M)]
    for c in range(n):
        p = next((r for r in range(c, n) if X[r][c] != 0), None)
        if p is None:
            raise Refusal("inverse: singular")
        X[c], X[p] = X[p], X[c]
        X[c] = [x / X[c][c] for x in X[c]]
        for r in range(n):
            if r != c and X[r][c] != 0:
                f = X[r][c]
                X[r] = [a - f * b for a, b in zip(X[r], X[c])]
    return [r[n:] for r in X]


def integer_inverse(M):
    inv = inverse_exact(M)
    if any(x.denominator != 1 for r in inv for x in r):
        raise Refusal("not unimodular: the inverse is not an integer matrix")
    return [[int(x) for x in r] for r in inv]


def emit_certificate(A):
    """Smith certificate with inverses: U A V = D, L U = I, V R = I."""
    A = cb._check_int_matrix(A, "A")
    U, D, V = snf(A)
    return {"U": U, "L": integer_inverse(U), "V": V, "R": integer_inverse(V), "D": D}


def verify_certificate(A, U, L, V, R, D):
    """Checks by integer identities only (no determinant). Returns the diagonal."""
    A = cb._check_int_matrix(A, "A")
    m, n = len(A), len(A[0])
    for name, M, shape in (("U", U, (m, m)), ("L", L, (m, m)), ("V", V, (n, n)),
                           ("R", R, (n, n)), ("D", D, (m, n))):
        M = cb._check_int_matrix(M, name)
        if (len(M), len(M[0])) != shape:
            raise Refusal(f"{name}: wrong shape")
    if mat_mul(mat_mul(U, A), V) != [list(r) for r in D]:
        raise Refusal("U A V != D")
    if mat_mul(L, U) != identity(m):
        raise Refusal("L U != I: U has no supplied integer inverse")
    if mat_mul(V, R) != identity(n):
        raise Refusal("V R != I: V has no supplied integer inverse")
    if any(D[i][j] for i in range(m) for j in range(n) if i != j):
        raise Refusal("D is not diagonal")
    ds = [D[i][i] for i in range(min(m, n))]
    if any(d < 0 for d in ds):
        raise Refusal("D has a negative entry")
    nz = [d for d in ds if d]
    if ds != nz + [0] * (len(ds) - len(nz)) or any(b % a for a, b in zip(nz, nz[1:])):
        raise Refusal("D breaks the divisibility chain")
    return ds


def image_membership(A, cert, z):
    """The cokernel criterion: z in im A iff d_i | (U z)_i for each row (d_i = 0 past the
    diagonal). Returns a replayed preimage or a re-checked cocycle witness."""
    ds = verify_certificate(A, **cert)
    m, n = len(A), len(A[0])
    z = cb._check_int_vec(z, "z", m)
    Uz = mat_vec(cert["U"], z)
    y = [0] * n
    for i in range(m):
        d = ds[i] if i < len(ds) else 0
        if (d == 0 and Uz[i] != 0) or (d != 0 and Uz[i] % d):
            cb.verify_cocycle_witness(A, z, cert["U"][i], d)
            return {"member": False, "row": cert["U"][i], "modulus": d}
        if d:
            y[i] = Uz[i] // d
    x = mat_vec(cert["V"], y)
    cb.verify_preimage(A, z, x)
    return {"member": True, "preimage": x}


# ---------------------------------------------------------------- rank certificates over Q
def _frac_matrix(M, name):
    if not isinstance(M, (list, tuple)) or not M or not isinstance(M[0], (list, tuple)):
        raise Refusal(f"{name}: not a nonempty matrix")
    w = len(M[0])
    out = []
    for r in M:
        if not isinstance(r, (list, tuple)) or len(r) != w:
            raise Refusal(f"{name}: ragged rows")
        for x in r:
            if type(x) not in (int, Fraction):
                raise Refusal(f"{name}: entry {x!r} is not an exact rational")
        out.append([Fraction(x) for x in r])
    return out


def _fmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), Fraction(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def _transpose(A):
    return [list(c) for c in zip(*A)]


def emit_rank_certificate(M):
    """M = C F with C the pivot columns and F the nonzero rows of the reduced row echelon
    form; L = (C^T C)^-1 C^T and R = F^T (F F^T)^-1. Rank 0 gives r = 0 and no factors."""
    M = _frac_matrix(M, "M")
    m, n = len(M), len(M[0])
    X = [r[:] for r in M]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, m) if X[i][c] != 0), None)
        if p is None:
            continue
        X[r], X[p] = X[p], X[r]
        X[r] = [x / X[r][c] for x in X[r]]
        for i in range(m):
            if i != r and X[i][c] != 0:
                f = X[i][c]
                X[i] = [a - f * b for a, b in zip(X[i], X[r])]
        piv.append(c)
        r += 1
    if r == 0:
        return {"r": 0, "U": [], "V": [], "L": [], "R": []}
    C = [[M[i][c] for c in piv] for i in range(m)]
    F = X[:r]
    Ct, Ft = _transpose(C), _transpose(F)
    L = _fmul(inverse_exact(_fmul(Ct, C)), Ct)
    R = _fmul(Ft, inverse_exact(_fmul(F, Ft)))
    return {"r": r, "U": C, "V": F, "L": L, "R": R}


def verify_rank_certificate(M, r, U, V, L, R):
    """Accept iff M = U V, L U = I_r, V R = I_r with the declared shapes."""
    M = _frac_matrix(M, "M")
    m, n = len(M), len(M[0])
    if type(r) is not int or r < 0 or r > min(m, n):
        raise Refusal("rank dimension out of range")
    if r == 0:
        if any(x for row in M for x in row):
            raise Refusal("r = 0 but M != 0")
        return 0
    U, V, L, R = (_frac_matrix(X, nm) for X, nm in ((U, "U"), (V, "V"), (L, "L"), (R, "R")))
    for nm, X, shape in (("U", U, (m, r)), ("V", V, (r, n)), ("L", L, (r, m)), ("R", R, (n, r))):
        if (len(X), len(X[0])) != shape:
            raise Refusal(f"{nm}: wrong shape")
    I = [[Fraction(int(i == j)) for j in range(r)] for i in range(r)]
    if _fmul(U, V) != M:
        raise Refusal("M != U V")
    if _fmul(L, U) != I:
        raise Refusal("L U != I_r")
    if _fmul(V, R) != I:
        raise Refusal("V R != I_r")
    return r


# ---------------------------------------------------------------- GF(2)
def rank2(M):
    rows = [sum((x & 1) << j for j, x in enumerate(r)) for r in M]
    rank = 0
    while rows:
        p = rows.pop()
        if p:
            rank += 1
            low = p & -p
            rows = [q ^ p if q & low else q for q in rows]
    return rank


def nullspace2(M, n):
    """Basis (0/1 lists of length n) of {x : M x = 0 mod 2}."""
    R = [[x & 1 for x in r] for r in M]
    piv, r = [], 0
    for c in range(n):
        p = next((i for i in range(r, len(R)) if R[i][c]), None)
        if p is None:
            continue
        R[r], R[p] = R[p], R[r]
        for i in range(len(R)):
            if i != r and R[i][c]:
                R[i] = [a ^ b for a, b in zip(R[i], R[r])]
        piv.append(c)
        r += 1
    basis = []
    for f in (c for c in range(n) if c not in piv):
        x = [0] * n
        x[f] = 1
        for i, c in enumerate(piv):
            x[c] = R[i][f]
        basis.append(x)
    return basis


# ---------------------------------------------------------------- complexes
def simplicial(facets):
    """Cell counts and integer boundary matrices d_k (n_(k-1) x n_k) of a simplicial complex."""
    faces = set()
    for f in facets:
        f = tuple(sorted(f))
        for k in range(1, len(f) + 1):
            faces.update(combinations(f, k))
    top = max(len(f) for f in faces) - 1
    cells = [sorted(s for s in faces if len(s) == k + 1) for k in range(top + 1)]
    index = [{s: i for i, s in enumerate(c)} for c in cells]
    ds = []
    for k in range(1, top + 1):
        d = [[0] * len(cells[k]) for _ in cells[k - 1]]
        for j, s in enumerate(cells[k]):
            for t in range(len(s)):
                d[index[k - 1][s[:t] + s[t + 1:]]][j] += (-1) ** t
        ds.append(d)
    return [len(c) for c in cells], ds


def factors(M):
    if not M or not M[0] or not any(any(r) for r in M):
        return []
    cert = emit_certificate(M)
    ds = verify_certificate(M, **cert)
    return [d for d in ds if d]


def integral_homology(dims, ds):
    out = []
    for k in range(len(dims)):
        below = len(factors(ds[k - 1])) if k >= 1 else 0
        above = factors(ds[k]) if k < len(ds) else []
        free = dims[k] - below - len(above)
        if free < 0:
            raise Refusal("ranks exceed the number of cells")
        out.append((free, [d for d in above if d > 1]))
    return out


def f2_dims(dims, ds):
    """dim H^k(F2) = n_k - rank2(d_(k+1)) - rank2(d_k)."""
    r = [rank2(d) if d and d[0] else 0 for d in ds]
    return [dims[k] - (r[k] if k < len(ds) else 0) - (r[k - 1] if k >= 1 else 0)
            for k in range(len(dims))]


def uct_dims(dims, ds):
    h = integral_homology(dims, ds)
    t = [sum(1 for d in tors if d % 2 == 0) for _, tors in h]
    return [h[k][0] + t[k] + (t[k - 1] if k else 0) for k in range(len(dims))]


SURFACES = {
    "circle": [(0, 1), (1, 2), (0, 2)],
    "disk": [(0, 1, 2)],
    "sphere": [(0, 1, 2), (0, 1, 3), (0, 2, 3), (1, 2, 3)],
    "octahedron": [(a, b, c) for a in (0, 1) for b in (2, 3) for c in (4, 5)],
    "torus": [t for i in range(7) for t in ((i, (i + 1) % 7, (i + 3) % 7), (i, (i + 2) % 7, (i + 3) % 7))],
    "projective plane": [(0, 1, 2), (0, 2, 3), (0, 3, 4), (0, 4, 5), (0, 1, 5), (1, 2, 4), (2, 3, 5),
                         (1, 3, 4), (2, 4, 5), (1, 3, 5)],
    "Mobius band": [(i, (i + 1) % 5, (i + 2) % 5) for i in range(5)],
}
F2_TABLE = {"circle": [1, 1], "disk": [1, 0, 0], "sphere": [1, 0, 1], "octahedron": [1, 0, 1],
            "torus": [1, 2, 1], "projective plane": [1, 1, 1], "Mobius band": [1, 1, 0]}
COUNT_TABLE = {"torus": (8, 6, 2), "projective plane": (6, 5, 1), "Mobius band": (5, 4, 1),
               "octahedron": (5, 5, 0), "sphere": (3, 3, 0), "circle": (3, 2, 1), "disk": (2, 2, 0)}
CELLS = {  # one vertex; (dims, [d1, d2])
    "projective plane cell": ([1, 1, 1], [[[0]], [[2]]]),
    "Klein bottle cell": ([1, 2, 1], [[[0, 0]], [[0], [2]]]),
    "torus cell": ([1, 2, 1], [[[0, 0]], [[0], [0]]]),
    "degree-3 face": ([1, 1, 1], [[[0]], [[3]]]),
    "degree-4 face": ([1, 1, 1], [[[0]], [[4]]]),
}
CELL_HOMOLOGY = {
    "projective plane cell": [(1, []), (0, [2]), (0, [])],
    "Klein bottle cell": [(1, []), (1, [2]), (0, [])],
    "torus cell": [(1, []), (2, []), (1, [])],
    "degree-3 face": [(1, []), (0, [3]), (0, [])],
    "degree-4 face": [(1, []), (0, [4]), (0, [])],
}
CELL_F2 = {"projective plane cell": [1, 1, 1], "Klein bottle cell": [1, 2, 1], "torus cell": [1, 2, 1],
           "degree-3 face": [1, 0, 0], "degree-4 face": [1, 1, 1]}


def complex_data(name):
    return CELLS[name] if name in CELLS else simplicial(SURFACES[name])


# ---------------------------------------------------------------- Bockstein
def bockstein(ds, k, c):
    """Lift the 0/1 cocycle c of degree k, apply the integral coboundary d_(k+1)^T, halve,
    reduce mod 2. Refusal when c is not a mod-2 cocycle."""
    d = ds[k]
    cob = vec_mat(c, d)  # (delta c)_j = sum_i c_i d[i][j]
    if any(x % 2 for x in cob):
        raise Refusal("not a mod-2 cocycle")
    return [(x // 2) % 2 for x in cob]


def bockstein_rank(dims, ds, k):
    """Rank of beta : H^k(F2) -> H^(k+1)(F2), with B^(k+1) spanned by d_(k+1)^T applied to
    the unit cochains."""
    if k + 1 >= len(dims):
        raise Refusal("Bockstein needs degree k + 1 in the complex")
    Z = nullspace2(cb_transpose(ds[k]), dims[k])
    B = [vec_mat([int(i == j) for j in range(dims[k])], ds[k]) for i in range(dims[k])] if k < len(ds) else []
    Bn = [[x & 1 for x in b] for b in B]
    images = [bockstein(ds, k, c) for c in Z]
    if dims[k + 1] == 0:
        return 0
    return rank2(Bn + images) - rank2(Bn) if Bn else rank2(images)


def cb_transpose(M):
    return [list(c) for c in zip(*M)]


# ---------------------------------------------------------------- flat Z/n classes
def flat_count_formula(V, edges, faces, n):
    """n^(z - r) * prod gcd(d_i, n) with z off-tree edges and d_i the invariant factors of
    the face-boundary matrix in off-tree coordinates."""
    if type(n) is not int or n < 1:
        raise Refusal("group order must be a positive int")
    parent = list(range(V))

    def find(a):
        while parent[a] != a:
            parent[a] = parent[parent[a]]
            a = parent[a]
        return a
    off = []
    for e, (s, t) in enumerate(edges):
        a, b = find(s), find(t)
        if a == b:
            off.append(e)
        else:
            parent[a] = b
    col = {e: i for i, e in enumerate(off)}
    M = [[0] * len(off) for _ in faces]
    for f, steps in enumerate(faces):
        for e, sgn in steps:
            if e in col:
                M[f][col[e]] += sgn
    fs = factors(M) if faces and off else []
    count = n ** (len(off) - len(fs))
    for d in fs:
        count *= gcd(d, n)
    return count


def flat_count_brute(V, edges, faces, n):
    """Gauge orbits of flat Z/n edge assignments, by enumeration of all n^E assignments and
    all n^V gauges (shares no code with the formula)."""
    E = len(edges)
    seen, classes = set(), 0
    for a in product(range(n), repeat=E):
        if a in seen:
            continue
        if not all(sum(s * a[e] for e, s in f) % n == 0 for f in faces):
            continue
        classes += 1
        for g in product(range(n), repeat=V):
            seen.add(tuple((a[e] + g[t] - g[s]) % n for e, (s, t) in enumerate(edges)))
    return classes


FLAT = {  # name: (V, edges, faces, closed form)
    "path": (3, [(0, 1), (1, 2)], [], lambda n: 1),
    "triangle graph": (3, [(0, 1), (1, 2), (2, 0)], [], lambda n: n),
    "theta graph": (4, [(0, 1), (1, 2), (2, 3), (3, 0), (0, 2)], [], lambda n: n * n),
    "two triangles": (6, [(0, 1), (1, 2), (2, 0), (3, 4), (4, 5), (5, 3)], [], lambda n: n * n),
    "disk": (3, [(0, 1), (1, 2), (2, 0)], [[(0, 1), (1, 1), (2, 1)]], lambda n: 1),
    "sphere": (4, [(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)],
               [[(0, 1), (3, 1), (1, -1)], [(0, 1), (4, 1), (2, -1)], [(1, 1), (5, 1), (2, -1)],
                [(3, 1), (5, 1), (4, -1)]], lambda n: 1),
    "torus 2x2": (4, [(0, 1), (1, 0), (2, 3), (3, 2), (0, 2), (1, 3), (2, 0), (3, 1)],
                  [[(2 * r + c, 1), (4 + 2 * r + (c + 1) % 2, 1), (2 * ((r + 1) % 2) + c, -1), (4 + 2 * r + c, -1)]
                   for r in range(2) for c in range(2)], lambda n: n * n),
    "torus cell": (3, [(0, 1), (1, 0), (0, 2), (2, 0)],
                   [[(0, 1), (1, 1), (2, 1), (3, 1), (1, -1), (0, -1), (3, -1), (2, -1)]], lambda n: n * n),
    "projective plane cell": (1, [(0, 0)], [[(0, 1), (0, 1)]], lambda n: gcd(2, n)),
    "Klein bottle cell": (2, [(0, 0), (0, 1), (1, 0)],
                          [[(0, 1), (1, 1), (2, 1), (0, -1), (1, 1), (2, 1)]], lambda n: n * gcd(2, n)),
    "degree-3 face": (1, [(0, 0)], [[(0, 3)]], lambda n: gcd(3, n)),
    "degree-4 face": (1, [(0, 0)], [[(0, 4)]], lambda n: gcd(4, n)),
}


# ---------------------------------------------------------------- observer soundness
def observer_soundness(D, Q):
    """Sound iff rank(Q D) = rank(D) over Q; when unsound, a witness v with D v != 0 and
    Q D v = 0 from the basis of ker(Q D)."""
    Df, Qf = _frac_matrix(D, "D"), _frac_matrix(Q, "Q")
    if len(Qf[0]) != len(Df):
        raise Refusal("Q columns != D rows")
    QD = _fmul(Qf, Df)
    rd, rqd = rank_exact(Df), rank_exact(QD)
    if rd == rqd:
        return {"sound": True, "rank_D": rd, "rank_QD": rqd}
    n = len(Df[0])
    for f in range(n):  # free columns of QD give a kernel basis; solve_exact sets other free vars 0
        col = [-row[f] for row in QD]
        rest = [[row[j] if j != f else Fraction(0) for j in range(n)] for row in QD]
        x = solve_exact(rest, col)
        if x is None:
            continue
        x[f] = Fraction(1)
        if any(dot(r, x) for r in QD):
            continue
        if any(dot(r, x) for r in Df):
            verify_unsoundness_witness(D, Q, x)
            return {"sound": False, "rank_D": rd, "rank_QD": rqd, "witness": x}
    raise Refusal("ranks differ but no kernel basis vector of QD lies outside ker D")


def verify_unsoundness_witness(D, Q, v):
    """D v != 0 and Q (D v) = 0, without forming Q D."""
    Df, Qf = _frac_matrix(D, "D"), _frac_matrix(Q, "Q")
    if not isinstance(v, (list, tuple)) or len(v) != len(Df[0]) or any(type(x) not in (int, Fraction) for x in v):
        raise Refusal("witness: wrong length or inexact entry")
    Dv = [dot(r, v) for r in Df]
    if not any(Dv):
        raise Refusal("forged witness: D v = 0")
    if any(dot(r, Dv) for r in Qf):
        raise Refusal("forged witness: Q D v != 0")


def _rank_by_minors_2(M):
    """Rank of a 2-row integer matrix from its entries and 2 x 2 minors."""
    if not any(any(r) for r in M):
        return 0
    c = len(M[0])
    return 2 if any(M[0][i] * M[1][j] - M[0][j] * M[1][i] for i in range(c) for j in range(i + 1, c)) else 1


def _oracle_unsound(D, Q):
    """im D meets ker Q nontrivially (D is 2 x 3, Q is 1 x 2), by minors only."""
    if not any(Q[0]):
        return any(any(r) for r in D)
    k = [-Q[0][1], Q[0][0]]
    aug = [D[0] + [k[0]], D[1] + [k[1]]]
    return _rank_by_minors_2(aug) == _rank_by_minors_2(D)


# ---------------------------------------------------------------- cases
def _expected_2x3(e):
    d1 = 0
    for x in e:
        d1 = gcd(d1, x)
    m = [e[0] * e[4] - e[1] * e[3], e[0] * e[5] - e[2] * e[3], e[1] * e[5] - e[2] * e[4]]
    g2 = 0
    for x in m:
        g2 = gcd(g2, x)
    if d1 == 0:
        return []
    return [d1] if g2 == 0 else [d1, g2 // d1]


def _valid_cases():
    def grid():
        for e in product((-1, 0, 1), repeat=6):
            A = [list(e[:3]), list(e[3:])]
            cert = emit_certificate(A)
            ds = [d for d in verify_certificate(A, **cert) if d]
            if ds != _expected_2x3(e):
                raise Refusal(f"{A}: {ds} != determinantal divisors {_expected_2x3(e)}")
            verify_snf(A, cert["U"], cert["D"], cert["V"])
        return "729 matrices: factors = determinantal divisors, L U = V R = I"

    def fixtures():
        tri = [[-1, 0, 1], [1, -1, 0], [0, 1, -1]]
        got = [factors([[2, 0], [0, 3]]), factors([[2, 4], [6, 8]]), factors(tri)]
        assert got == [[1, 6], [2, 4], [1, 1]], got
        return f"diag(2,3) -> {got[0]}, [[2,4],[6,8]] -> {got[1]}, triangle incidence -> {got[2]}"

    def rp2_membership():
        d1, d2, z = cb.rp2_data()
        cert = emit_certificate(d2)
        r = image_membership(d2, cert, z)
        r2 = image_membership(d2, cert, [2 * x for x in z])
        assert not r["member"] and r["modulus"] == 2 and r2["member"], (r, r2)
        assert [d for d in verify_certificate(d2, **cert) if d] == [1] * 9 + [2]
        return "factors 1x9, 2; z refused with a mod-2 row, 2z replayed"

    def cells():
        out = []
        for name, (dims, ds) in CELLS.items():
            h = integral_homology(dims, ds)
            assert h == CELL_HOMOLOGY[name], (name, h)
            out.append(f"{name} {h}")
        return "; ".join(out)

    def surfaces():
        h = integral_homology(*complex_data("projective plane"))
        t = integral_homology(*complex_data("torus"))
        assert h == [(1, []), (0, [2]), (0, [])] and t == [(1, []), (2, []), (1, [])], (h, t)
        return f"RP^2 {h}; torus {t}"

    def uct():
        names = list(SURFACES) + list(CELLS)
        for name in names:
            dims, ds = complex_data(name)
            a, b = f2_dims(dims, ds), uct_dims(dims, ds)
            want = F2_TABLE.get(name) or CELL_F2[name]
            if not (a == b == want):
                raise Refusal(f"{name}: GF(2) {a}, UCT {b}, table {want}")
        return f"{len(names)} complexes: GF(2) dims = rank H_k + t_k + t_(k-1) = table"

    def counts():
        out = []
        for name, (zx, bx, hx) in COUNT_TABLE.items():
            dims, ds = complex_data(name)
            E = dims[1]
            zr = E - (rank2(ds[1]) if len(ds) > 1 else 0)
            br = rank2(ds[0])
            assert (zr, br, zr - br) == (zx, bx, hx), (name, zr, br)
            if E <= 15:
                d2 = ds[1] if len(ds) > 1 else []
                zc = sum(1 for s in product((0, 1), repeat=E)
                         if not d2 or all(x % 2 == 0 for x in vec_mat(list(s), d2)))
                bc = len({tuple(x % 2 for x in vec_mat(list(g), ds[0]))
                          for g in product((0, 1), repeat=dims[0])})
                assert (zc, bc) == (2 ** zx, 2 ** bx), (name, zc, bc)
            out.append(f"{name} {(zx, bx, hx)}")
        return "; ".join(out) + " (brute force where E <= 15)"

    def even_weight():
        for name in ("sphere", "octahedron", "projective plane", "torus"):
            dims, ds = complex_data(name)
            d2 = ds[1]
            assert all(sum(abs(x) for x in row) == 2 for row in d2), name  # every edge on two faces
            if dims[1] <= 15:
                images = {tuple(x % 2 for x in vec_mat(list(s), d2)) for s in product((0, 1), repeat=dims[1])}
                for w in product((0, 1), repeat=dims[2]):
                    assert (w in images) == (sum(w) % 2 == 0), (name, w)
        return "closed surfaces: delta s = w solvable iff w has even weight (sphere, octahedron, RP^2)"

    def torsor():
        dims, ds = complex_data("projective plane")
        d2 = ds[1]
        sols = {}
        for s in product((0, 1), repeat=dims[1]):
            sols.setdefault(tuple(x % 2 for x in vec_mat(list(s), d2)), []).append(s)
        zc = len(sols.get(tuple([0] * dims[2]), []))
        assert all(len(v) == zc for v in sols.values()) and zc == 2 ** 6
        return f"RP^2: every solvable w has exactly |Z^1| = {zc} solutions"

    def bock():
        res = {}
        for name, k in (("projective plane", 1), ("projective plane", 0), ("torus", 1), ("sphere", 1),
                        ("projective plane cell", 1), ("Klein bottle cell", 1), ("torus cell", 1),
                        ("degree-4 face", 1), ("degree-3 face", 1)):
            res[(name, k)] = bockstein_rank(*complex_data(name), k)
        want = {("projective plane", 1): 1, ("projective plane", 0): 0, ("torus", 1): 0, ("sphere", 1): 0,
                ("projective plane cell", 1): 1, ("Klein bottle cell", 1): 1, ("torus cell", 1): 0,
                ("degree-4 face", 1): 0, ("degree-3 face", 1): 0}
        assert res == want, res
        dims, ds = complex_data("projective plane")
        c = nullspace2(cb_transpose(ds[1]), dims[1])
        Bn = [[x & 1 for x in vec_mat([int(i == j) for j in range(dims[1])], ds[1])] for i in range(dims[1])]
        base = None
        for z in c:
            if rank2(Bn + [bockstein(ds, 1, z)]) > rank2(Bn):
                base = z
                break
        for g in product((0, 1), repeat=dims[0]):
            shift = [(a + b) % 2 for a, b in zip(base, vec_mat(list(g), ds[0]))]
            diff = [(a + b) % 2 for a, b in zip(bockstein(ds, 1, base), bockstein(ds, 1, shift))]
            assert rank2(Bn + [diff]) == rank2(Bn)
        return "ranks: RP^2 H^1 1, H^0 0, torus 0, Klein cell 1, Z/4 face 0; RP^2 class independent of 64 shifts"

    def flat():
        rows = []
        for name, (V, edges, faces, closed) in FLAT.items():
            for n in range(1, 7):
                if flat_count_formula(V, edges, faces, n) != closed(n):
                    raise Refusal(f"{name}, Z/{n}: formula != closed form")
                if n ** len(edges) <= 5000:
                    if flat_count_brute(V, edges, faces, n) != closed(n):
                        raise Refusal(f"{name}, Z/{n}: gauge-orbit count != closed form")
            rows.append(name)
        return f"{len(rows)} complexes, n = 1..6: formula = closed form = gauge orbits (n^E <= 5000)"

    def rank_certs():
        import random
        rnd = random.Random(3)
        for _ in range(60):
            m, n = rnd.randint(1, 4), rnd.randint(1, 4)
            M = [[Fraction(rnd.randint(-3, 3), rnd.randint(1, 3)) for _ in range(n)] for _ in range(m)]
            if rnd.random() < 0.3 and m > 1:
                M[-1] = [2 * x for x in M[0]]
            c = emit_rank_certificate(M)
            r = verify_rank_certificate(M, **c)
            assert r == rank_exact(M), (M, r)
        return "60 random rational matrices: M = UV, LU = VR = I_r, r = elimination rank"

    def soundness_grid():
        bad = 0
        for e in product((-1, 0, 1), repeat=6):
            D = [list(e[:3]), list(e[3:])]
            for q in product((-1, 0, 1), repeat=2):
                if not any(any(r) for r in D):
                    continue
                Q = [list(q)]
                r = observer_soundness(D, Q)
                if r["sound"] == _oracle_unsound(D, Q):
                    raise Refusal(f"D={D}, Q={Q}: verdict disagrees with the minor oracle")
                bad += not r["sound"]
        return f"728 nonzero D x 9 observers: verdict = minor oracle; {bad} unsound with checked witnesses"

    def euler():
        dims, ds = complex_data("projective plane")
        r1, r2 = rank_exact(ds[0]), rank_exact(ds[1])
        good = [dims[0] - r1, dims[1] - r1 - r2, dims[2] - r2]
        wrong = [dims[0] - r1, dims[1] - r1 - (r2 - 1), dims[2] - (r2 - 1)]
        chi = dims[0] - dims[1] + dims[2]
        assert good != wrong
        assert good[0] - good[1] + good[2] == wrong[0] - wrong[1] + wrong[2] == chi
        return f"Betti {good} and the wrong {wrong} both give chi = {chi}: the identity is not evidence"

    return [("snf:determinantal_divisor_grid", grid), ("snf:fixtures", fixtures),
            ("snf:rp2_membership", rp2_membership), ("homology:cells", cells),
            ("homology:surfaces", surfaces), ("uct:f2_from_integral", uct),
            ("f2:cocycle_counts", counts), ("f2:even_weight", even_weight), ("f2:torsor", torsor),
            ("bockstein:ranks_and_shift", bock), ("flat:zn_class_counts", flat),
            ("rank:certificates", rank_certs), ("observer:soundness_grid", soundness_grid),
            ("euler:not_evidence", euler)]


def _refusal_cases():
    A = [[2, 4], [6, 8]]
    good = emit_certificate(A)

    def with_(**kw):
        c = dict(good)
        c.update(kw)
        return c

    def not_unimodular():
        integer_inverse([[2, 0], [0, 1]])

    def forged_left():
        verify_certificate(A, **with_(L=[[1, 0], [0, 1]]))

    def forged_right():
        verify_certificate(A, **with_(R=[[1, 0], [0, 1]]))

    def wrong_product():
        verify_certificate(A, **with_(D=[[2, 0], [0, 8]]))

    def chain():
        verify_certificate([[2, 0], [0, 3]], U=identity(2), L=identity(2), V=identity(2), R=identity(2),
                           D=[[2, 0], [0, 3]])

    def negative():
        verify_certificate([[-2]], U=[[1]], L=[[1]], V=[[1]], R=[[1]], D=[[-2]])

    def nondiag():
        verify_certificate([[1, 1], [0, 1]], U=identity(2), L=identity(2), V=identity(2), R=identity(2),
                           D=[[1, 1], [0, 1]])

    def float_entry():
        emit_certificate([[2.0]])

    def bool_entry():
        verify_certificate([[True]], U=[[1]], L=[[1]], V=[[1]], R=[[1]], D=[[1]])

    def forged_cocycle():
        cb.verify_cocycle_witness([[2]], [1], [1], 4)

    M = [[1, 2], [2, 4]]
    rc = emit_rank_certificate(M)

    def rank_forged_L():
        verify_rank_certificate(M, **dict(rc, L=[[Fraction(1), Fraction(1)]]))

    def rank_overclaim():
        verify_rank_certificate(M, r=2, U=[[1, 0], [0, 1]], V=M, L=[[1, 0], [0, 1]], R=[[1, 0], [0, 1]])

    def rank_product():
        verify_rank_certificate(M, **dict(rc, V=[[Fraction(1), Fraction(3)]]))

    def rank_float():
        verify_rank_certificate([[0.5]], r=1, U=[[1]], V=[[0.5]], L=[[1]], R=[[2]])

    def witness_in_ker_D():
        verify_unsoundness_witness([[1, 1, 0], [0, 0, 0]], [[0, 1]], [1, -1, 0])

    def witness_seen():
        verify_unsoundness_witness([[1, 0, 0], [0, 1, 0]], [[1, 0]], [1, 0, 0])

    def not_cocycle():
        bockstein([[[0]], [[3]]], 1, [1])

    def bad_order():
        flat_count_formula(1, [(0, 0)], [[(0, 2)]], 0)

    return [("refusal:not_unimodular", not_unimodular), ("refusal:forged_left_inverse", forged_left),
            ("refusal:forged_right_inverse", forged_right), ("refusal:wrong_product", wrong_product),
            ("refusal:broken_chain", chain), ("refusal:negative_entry", negative),
            ("refusal:not_diagonal", nondiag), ("refusal:float_entry", float_entry),
            ("refusal:bool_entry", bool_entry), ("refusal:forged_cocycle_row", forged_cocycle),
            ("refusal:rank_forged_left", rank_forged_L), ("refusal:rank_overclaim", rank_overclaim),
            ("refusal:rank_wrong_factorization", rank_product), ("refusal:rank_float", rank_float),
            ("refusal:witness_in_kernel_of_D", witness_in_ker_D),
            ("refusal:witness_seen_by_observer", witness_seen),
            ("refusal:bockstein_of_non_cocycle", not_cocycle), ("refusal:group_order_zero", bad_order)]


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
