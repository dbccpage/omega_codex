#!/usr/bin/env python3
"""Exact censuses of Kochen-Specker ray sets and frame-function polytopes, each emitted as
a certificate and re-verified by an independent checker. Every figure is
FINITE_COMPUTATION over Fraction, Int and Q(sqrt d); no float is used or accepted.

Sources (read-only references; the statements are reconstructed, no legacy data file is
loaded and no legacy code is ported):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/rust/src/finite_probability/cabello_certificates.rs (`certify`, spectral classes),
  code/rust/src/finite_probability/frame_polytope.rs (`FrameSystem`, vertex enumeration),
  code/python/src/qm/cabello_frame.py (`certify`),
  code/rust/src/qm/campaigns/gleason.rs (`verify_clifton_kent_polytope`),
  code/rust/src/qm/campaigns/context_thresholds.rs (`evaluate_peres_33_rays`,
  `evaluate_conductor_12_search`),
  vendor/engine/engine_quantum_physics/src/kochen_specker.rs (Cabello table, Peres seeds),
  dag/derivations/10_finite_qm_core/sources/finite_quantum_mechanics.md sections 9 and 11.5,
  dag/derivations/10_finite_qm_core/sources/frame_function_finite_map.md (QM-210),
  dag/derivations/10_finite_qm_core/tfq_1016_fq_cabello_frame_polytope_146.md,
  code/rust/src/dag_witnesses.rs (the literals 2 + 72 + 72 and 50 + 96),
  dag/derivations/independent/fq-gleason-qi3-frame-functions.md section 2 and
  lean4/BornGaussianRationalNoColouring.lean (the 49-ray Q^3 instance).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_quantum_physics/src/quantum_import_finite_maps.rs (`CABELLO_BASES`,
  `peres_24_bases`, `gleason_nullity`, `evaluate_qm210_frame_function`, `f2_eliminate`).

Cases (each builds a certificate; `verify_*` re-checks it from the rays alone):
1. cabello_146. The frame polytope {f >= 0, A f = 1} of the 18 Cabello rays in Z^4 (TFQM
   ray order) has exactly 146 vertices. Enumeration A visits all C(18,9) = 48620 column
   supports and solves A_S x = 1 by fraction-free elimination, with no graph prefilter.
   Enumeration B lists the edge sets of the frame multigraph (frames as vertices, rays as
   edges) whose components are single edges (weight 1) or odd cycles (weight 1/2) and cover
   every frame. The two sets must agree, and the checker binds the declared rays and their
   order and requires 146. Every vertex is half-integral, feasible and basic
   (support columns independent). Support types: three triangles 2, a 9-cycle 48, a
   triangle and three edges 24, a 5-cycle and two edges 36, a 7-cycle and one edge 36. So
   the legacy literals 2 + 72 + 72 and 50 + 96 read as {three triangles}, {5- or 7-cycle},
   {triangle and edges or 9-cycle}, and as {no weight-1 ray} + {some weight-1 ray}.
2. cabello_146_spectra. Each vertex f has a unique symmetric trace-one rho with
   r^T rho r / r^T r = f_r (the projectors span Sym_4, rank 10). Characteristic polynomials
   (Faddeev-LeVerrier, exact) fall in four classes with multiplicities 24, 72, 2, 48. Exact
   LDL^T: 26 vertices have rho + I/2 PSD and singular (lambda_min = -1/2), 120 have
   rho + I/4 positive definite, and no rho is PSD. Each vertex carries an integer vector v
   with v^T rho v < 0, searched in the box [-2, 2]^4.
3. gleason_nullity. For the PFP Cabello bases (prefixes of 3, 6, 9) and the 24-ray Peres
   set: Q-rank of the basis incidence 3/6/9/15, dim F 7/9/9/9, projector span 8/10/10/10,
   dim Q = span - 1 = 7/9/9/9, nullity 0. Every basis sums its projectors to I (so Q is
   inside F), hence F = Q. The same holds for the TFQM ordering of the 18 rays. Each rank
   carries a certificate (a nonzero r x r minor and n - r independent kernel vectors) that
   the checker tests on matrices it rebuilds from the declared bases.
4. f2_parity. Over F2 the two-valued systems have rank 8 (augmented 9) for Cabello and
   14 (augmented 15) for Peres 24, both inconsistent; every proper prefix of 1 to 8 Cabello
   bases has an exact {0,1} solution with one 1 per basis (exhibited). Certificates: an F2
   rank certificate and a vector y with y A = 0 and y . 1 = 1 (mod 2), which also rules out
   any {0,1} solution with one 1 per basis.
5. rho2_gap. rho2 = [[0,-1/4,0,0],[-1/4,1/2,0,1/4],[0,0,1/2,0],[0,1/4,0,0]] has trace 1, is
   nonnegative on all 18 PFP Cabello rays and all 24 Peres rays (minimum 0 on each), has
   leading 2 x 2 minor -1/16 and value -1/2 at (2,1,0,0).
6. clifton_kent_peres33. The Peres 33 rays over Q(sqrt 2) (seed list of the TFQM engine):
   72 orthogonal pairs, 16 triads, incidence rank 16, frame-function affine dimension 17,
   projector span 6 so trace-one forms give 5, excess 12. z is the first basis vector of the
   rational kernel of [A; q-rows] (q-rows: the rational and sqrt 2 parts of the five
   trace-free forms x^2-y^2, y^2-z^2, xy, xz, yz over |r|^2), scaled to max |z_r| = 1/10, and
   f = 1/3 + z. Then f sums to 1 on every triad, takes values in [7/30, 13/30], and f is
   not r -> r^T rho r/|r|^2 for any real symmetric rho: z != 0 and z is orthogonal to both
   rational parts of every trace-free row, so z . z = 0 would follow from z in their real
   span.
7. peres33_ks. No {0,1} assignment of the 33 rays has exactly one 1 per triad and at most
   one per orthogonal pair. The certificate is a binary decision tree; the checker replays
   unit propagation (its own code) at every node and closes every leaf by a violated
   constraint. Controls: the 16 triads alone are colourable (assignment exhibited); the
   first 40 rays of the extended Q(sqrt 3) seed list (the conductor-12 candidates) are
   colourable with their pairs and triads (assignment exhibited, a bounded search only).
8. q3_49. The 49 primitive integer rays in [-2,2]^3 with positive first nonzero
   coordinate have 138 orthogonal pairs and 26 internal orthogonal triples. Each pair is
   completed to a frame by its primitive cross product (60 completions leave the box),
   giving 86 frames on 109 vectors. No {0,1} assignment sums to 1 on all 86 (decision-tree
   certificate). Controls: the 26 internal triples alone are colourable (exhibited), and the
   pair inequalities alone are met by the zero assignment. A deletion-minimal core of 39
   frames on 54 vectors is unsatisfiable (decision tree of 6 leaves) and dropping any one
   frame leaves it colourable (39 witnesses). The core equals the one in
   lean4/WitnessedDifference/KochenSpeckerCore.lean (compared as integer data).

Refusals: a census with a dropped or forged vertex, a reordered ray list, a forged rank
certificate, a forged F2 inconsistency vector, a fractional F2 kernel vector, a forged
F2 rank 13 for Peres 24, an old-shape F2 certificate, a non-basic feasible point, a
non-orthogonal frame, a float entry, an enumeration budget below C(18,9), a forged
negative witness, a decision tree with an open leaf, a forged core witness, and a forged
Clifton-Kent residual.

Not checked: anything about dense or infinite ray sets, complex Hermitian forms beyond the
real rays used, minimality of any ray set among all KS sets (the core is deletion-minimal
inside the declared 86 frames only), or any real-valued statement.

Usage: python3 scripts/check_ks_frame_censuses.py [--json] [--certificates PATH]
Exit status 0 exactly when every valid case is accepted and every adversarial case refused.
"""
from __future__ import annotations

import argparse
import copy
import json
import re
import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN_CORE = ROOT / "lean4/WitnessedDifference/KochenSpeckerCore.lean"


class Refusal(Exception):
    """An input or a certificate was rejected."""


# ------------------------------------------------------------------ exact helpers
def _exact(x):
    if type(x) is bool or not isinstance(x, (int, Fraction, QS)):
        raise Refusal(f"entry {x!r} is not exact")
    return x


def parse_fraction(s):
    if type(s) is not str or not re.fullmatch(r"-?\d+(/\d+)?", s):
        raise Refusal(f"entry {s!r} is not an exact rational string")
    return Fraction(s)


def check_rays(rays, dim):
    out = []
    for r in rays:
        if len(r) != dim:
            raise Refusal("ray of wrong length")
        for x in r:
            if type(x) is not int:
                raise Refusal(f"ray entry {x!r} is not an int")
        if not any(r):
            raise Refusal("zero ray")
        out.append(tuple(r))
    return out


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def check_frames(rays, frames, dim):
    for f in frames:
        if len(f) != dim or len(set(f)) != dim or any(not 0 <= i < len(rays) for i in f):
            raise Refusal(f"frame {f} is not {dim} distinct declared rays")
        for i, j in combinations(f, 2):
            if dot(rays[i], rays[j]) != 0:
                raise Refusal(f"frame {f}: rays {i}, {j} are not orthogonal")


class QS:
    """a + b sqrt(d) with Fraction a, b and fixed squarefree d."""
    __slots__ = ("a", "b", "d")

    def __init__(self, a, b=0, d=2):
        self.a, self.b, self.d = Fraction(a), Fraction(b), d

    def _c(self, o):
        return o if isinstance(o, QS) else QS(o, 0, self.d)

    def __add__(self, o):
        o = self._c(o)
        return QS(self.a + o.a, self.b + o.b, self.d)
    __radd__ = __add__

    def __neg__(self):
        return QS(-self.a, -self.b, self.d)

    def __sub__(self, o):
        return self + (-self._c(o))

    def __rsub__(self, o):
        return self._c(o) - self

    def __mul__(self, o):
        o = self._c(o)
        return QS(self.a * o.a + self.d * self.b * o.b, self.a * o.b + self.b * o.a, self.d)
    __rmul__ = __mul__

    def inv(self):
        n = self.a * self.a - self.d * self.b * self.b
        if n == 0:
            raise ZeroDivisionError
        return QS(self.a / n, -self.b / n, self.d)

    def __truediv__(self, o):
        return self * self._c(o).inv()

    def __eq__(self, o):
        o = self._c(o)
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def is_zero(self):
        return self.a == 0 and self.b == 0


def is_zero(x):
    return x.is_zero() if isinstance(x, QS) else x == 0


def rank(rows):
    """Exact rank over Q or Q(sqrt d) (rows of Fraction/int or QS)."""
    m = [list(r) for r in rows]
    if not m:
        return 0
    rk, ncols = 0, len(m[0])
    for col in range(ncols):
        piv = next((r for r in range(rk, len(m)) if not is_zero(m[r][col])), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        p = m[rk][col]
        for r in range(len(m)):
            if r != rk and not is_zero(m[r][col]):
                fac = m[r][col] / p
                m[r] = [x - fac * y for x, y in zip(m[r], m[rk])]
        rk += 1
    return rk


def kernel_basis(rows, ncols):
    """Rational kernel basis via RREF (free columns in increasing order)."""
    m = [[Fraction(x) for x in r] for r in rows]
    pivots, rk = [], 0
    for col in range(ncols):
        piv = next((r for r in range(rk, len(m)) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        p = m[rk][col]
        m[rk] = [x / p for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                fac = m[r][col]
                m[r] = [x - fac * y for x, y in zip(m[r], m[rk])]
        pivots.append(col)
        rk += 1
    basis = []
    for fcol in (c for c in range(ncols) if c not in pivots):
        v = [Fraction(0)] * ncols
        v[fcol] = Fraction(1)
        for i, pc in enumerate(pivots):
            v[pc] = -m[i][fcol]
        basis.append(v)
    return basis


def solve_unique(rows, rhs):
    """Unique solution of a consistent system with full column rank, else Refusal."""
    n = len(rows[0])
    m = [[Fraction(x) for x in r] + [Fraction(b)] for r, b in zip(rows, rhs)]
    rk = 0
    piv_cols = []
    for col in range(n):
        piv = next((r for r in range(rk, len(m)) if m[r][col] != 0), None)
        if piv is None:
            raise Refusal("not full column rank")
        m[rk], m[piv] = m[piv], m[rk]
        p = m[rk][col]
        m[rk] = [x / p for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                fac = m[r][col]
                m[r] = [x - fac * y for x, y in zip(m[r], m[rk])]
        piv_cols.append(col)
        rk += 1
    if any(m[r][n] != 0 for r in range(rk, len(m))):
        raise Refusal("inconsistent system")
    return [m[i][n] for i in range(n)]


def bareiss_solve(M, b):
    """Fraction-free solve of a square integer system; None when singular."""
    n = len(M)
    a = [list(row) + [bb] for row, bb in zip(M, b)]
    prev = 1
    for k in range(n):
        p = next((i for i in range(k, n) if a[i][k]), None)
        if p is None:
            return None
        a[k], a[p] = a[p], a[k]
        akk = a[k][k]
        for i in range(k + 1, n):
            aik, ri, rk_ = a[i][k], a[i], a[k]
            for j in range(k + 1, n + 1):
                ri[j] = (ri[j] * akk - aik * rk_[j]) // prev
            ri[k] = 0
        prev = akk
    x = [Fraction(0)] * n
    for i in range(n - 1, -1, -1):
        s = Fraction(a[i][n]) - sum(Fraction(a[i][j]) * x[j] for j in range(i + 1, n))
        x[i] = s / a[i][i]
    return x


def f2_system(rows, rhs):
    """Rank of rows and of the augmented rows over F2."""
    def rk2(vs):
        vs = [int("".join(map(str, v)), 2) for v in vs]
        basis = []
        for v in vs:
            for bvec in basis:
                v = min(v, v ^ bvec)
            if v:
                basis.append(v)
        return len(basis)
    return rk2(rows), rk2([list(r) + [b] for r, b in zip(rows, rhs)])


def psd_status(M):
    """Exact symmetric elimination: ('pd' | 'psd' | 'not_psd')."""
    a = [[Fraction(x) for x in r] for r in M]
    n, definite = len(a), True
    for k in range(n):
        if a[k][k] < 0:
            return "not_psd"
        if a[k][k] == 0:
            definite = False
            if any(a[k][j] != 0 for j in range(k + 1, n)):
                return "not_psd"
            continue
        for i in range(k + 1, n):
            fac = a[i][k] / a[k][k]
            for j in range(k, n):
                a[i][j] -= fac * a[k][j]
    return "pd" if definite else "psd"


def shift(M, t):
    return [[x + (t if i == j else 0) for j, x in enumerate(r)] for i, r in enumerate(M)]


def charpoly(M):
    """Coefficients [1, c1, ..., cn] of det(tI - M), Faddeev-LeVerrier."""
    n = len(M)
    I = [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]
    mul = lambda A, B: [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)]
                        for i in range(n)]
    coeffs, Mk = [Fraction(1)], I
    for k in range(1, n + 1):
        AM = mul(M, Mk)
        c = -sum(AM[i][i] for i in range(n)) / k
        coeffs.append(c)
        Mk = [[AM[i][j] + (c if i == j else 0) for j in range(n)] for i in range(n)]
    return coeffs


def quad(M, v):
    return sum(Fraction(v[i]) * M[i][j] * v[j] for i in range(len(v)) for j in range(len(v)))


# ------------------------------------------------------------------ frame systems in Z^d
def incidence(n, frames):
    return [[1 if r in f else 0 for r in range(n)] for f in frames]


def projector_rows(rays):
    d = len(rays[0])
    coords = [(i, j) for i in range(d) for j in range(i, d)]
    rows = [[Fraction(r[i] * r[j] * (1 if i == j else 2), dot(r, r)) for i, j in coords]
            for r in rays]
    return rows, coords


def tomography(rays, f):
    rows, coords = projector_rows(rays)
    sol = solve_unique(rows, f)
    d = len(rays[0])
    rho = [[Fraction(0)] * d for _ in range(d)]
    for (i, j), v in zip(coords, sol):
        rho[i][j] = rho[j][i] = v
    return rho


def frame_function_of(rays, rho):
    return [quad(rho, r) / dot(r, r) for r in rays]


# TFQM ray order (engine kochen_specker.rs CABELLO_18_VECTORS); frames are recomputed.
CABELLO_RAYS = [(1, 1, 1, 1), (1, 1, 1, -1), (1, 1, 0, 0), (1, 1, -1, -1), (1, 0, 1, 0),
                (1, 0, 0, 1), (1, 0, 0, -1), (1, 0, -1, 0), (1, -1, 1, 1), (1, -1, 0, 0),
                (1, -1, -1, 1), (1, -1, -1, -1), (0, 1, 0, 1), (0, 1, 0, 0), (0, 1, -1, 0),
                (0, 0, 1, 0), (0, 0, 1, -1), (0, 0, 0, 1)]

# PFP CABELLO_BASES, in source order (a signed relabelling of the same configuration).
PFP_CABELLO_BASES = [
    [(0, 0, 0, 1), (0, 0, 1, 0), (1, 1, 0, 0), (1, -1, 0, 0)],
    [(0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0)],
    [(1, -1, 1, -1), (1, -1, -1, 1), (1, 1, 0, 0), (0, 0, 1, 1)],
    [(1, -1, 1, -1), (1, 1, 1, 1), (1, 0, -1, 0), (0, 1, 0, -1)],
    [(0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 0, 0, -1)],
    [(1, -1, -1, 1), (1, 1, 1, 1), (1, 0, 0, -1), (0, 1, -1, 0)],
    [(1, 1, -1, 1), (1, 1, 1, -1), (1, -1, 0, 0), (0, 0, 1, 1)],
    [(1, 1, -1, 1), (-1, 1, 1, 1), (1, 0, 1, 0), (0, 1, 0, -1)],
    [(1, 1, 1, -1), (-1, 1, 1, 1), (1, 0, 0, 1), (0, 1, -1, 0)],
]


def orthogonal_frames(rays, dim):
    return [f for f in combinations(range(len(rays)), dim)
            if all(dot(rays[a], rays[b]) == 0 for a, b in combinations(f, 2))]


def proportional(u, v):
    return all(u[i] * v[j] == u[j] * v[i] for i in range(len(u)) for j in range(len(u)))


def bases_system(bases):
    """Rays (first occurrence, up to proportionality) and frames as index tuples."""
    rays = []
    for b in bases:
        for v in b:
            if not any(proportional(v, r) for r in rays):
                rays.append(tuple(v))
    idx = lambda v: next(i for i, r in enumerate(rays) if proportional(v, r))
    return rays, [tuple(idx(v) for v in b) for b in bases]


def peres24_bases():
    cand = []
    for v in product((-1, 0, 1), repeat=4):
        nz = [x for x in v if x]
        if len(nz) in (1, 2, 4) and nz[0] == 1:
            cand.append(v)
    return [[cand[i] for i in f] for f in orthogonal_frames(cand, 4)]


# ------------------------------------------------------------------ case 1-2: Cabello 146
def enumerate_vertices_by_bases(rays, frames, budget):
    n, m = len(rays), len(frames)
    A = incidence(n, frames)
    if rank(A) != m:
        raise Refusal("incidence is not of full row rank")
    if type(budget) is not int or comb(n, m) > budget:
        raise Refusal("enumeration budget below the number of supports; no conclusion")
    found, examined = set(), 0
    for S in combinations(range(n), m):
        examined += 1
        x = bareiss_solve([[A[i][j] for j in S] for i in range(m)], [1] * m)
        if x is None or min(x) < 0:
            continue
        v = [Fraction(0)] * n
        for j, xx in zip(S, x):
            v[j] = xx
        found.add(tuple(v))
    return found, examined


def enumerate_vertices_by_graph(rays, frames):
    """Edge sets whose components are single edges (1) or odd cycles (1/2) covering all
    frames; requires every ray in exactly two frames."""
    n, m = len(rays), len(frames)
    ends = [tuple(k for k, f in enumerate(frames) if r in f) for r in range(n)]
    if any(len(e) != 2 for e in ends):
        raise Refusal("graph enumeration needs every ray in exactly two frames")
    found = set()
    for mask in range(1 << n):
        sup = [r for r in range(n) if mask >> r & 1]
        deg = [0] * m
        for r in sup:
            for k in ends[r]:
                deg[k] += 1
        if any(d not in (1, 2) for d in deg):
            continue
        parent = list(range(m))

        def root(x):
            while parent[x] != x:
                parent[x] = parent[parent[x]]
                x = parent[x]
            return x
        for r in sup:
            a, b = root(ends[r][0]), root(ends[r][1])
            parent[a] = b
        comps = {}
        for k in range(m):
            comps.setdefault(root(k), []).append(k)
        v, good = [Fraction(0)] * n, True
        for verts in comps.values():
            es = [r for r in sup if root(ends[r][0]) == root(verts[0])]
            if len(verts) == 2 and len(es) == 1 and all(deg[k] == 1 for k in verts):
                v[es[0]] = Fraction(1)
            elif (len(verts) % 2 == 1 and len(es) == len(verts)
                  and all(deg[k] == 2 for k in verts)):
                for r in es:
                    v[r] = Fraction(1, 2)
            else:
                good = False
                break
        if good:
            found.add(tuple(v))
    return found


def support_type(v, frames):
    n = len(v)
    ends = [tuple(k for k, f in enumerate(frames) if r in f) for r in range(n)]
    ones = sum(1 for x in v if x == 1)
    adj = {}
    for r in range(n):
        if v[r] == Fraction(1, 2):
            a, b = ends[r]
            adj.setdefault(a, []).append(b)
            adj.setdefault(b, []).append(a)
    seen, cyc = set(), []
    for s in adj:
        if s in seen:
            continue
        st, size = [s], 0
        while st:
            x = st.pop()
            if x not in seen:
                seen.add(x)
                size += 1
                st += adj[x]
        cyc.append(size)
    return f"{ones}e+" + "+".join(f"C{c}" for c in sorted(cyc))


CHARPOLY_CLASSES = {  # name: coefficients of det(tI - rho), multiplicity claimed
    "t^2(t-3/2)(t+1/2)": ([1, -1, Fraction(-3, 4), 0, 0], 24),
    "t^2(t^2-t-1/4)": ([1, -1, Fraction(-1, 4), 0, 0], 72),
    "(t-1)^2(t+1/2)^2": ([1, -1, Fraction(-3, 4), Fraction(1, 2), Fraction(1, 4)], 2),
    "(t^2-t/2-1/8)^2": ([1, -1, 0, Fraction(1, 8), Fraction(1, 64)], 48),
}


def build_cabello_146(budget=comb(18, 9)):
    rays = check_rays(CABELLO_RAYS, 4)
    frames = orthogonal_frames(rays, 4)
    found, examined = enumerate_vertices_by_bases(rays, frames, budget)
    verts = []
    for f in sorted(found):
        rho = tomography(rays, list(f))
        w = next((v for v in product(range(-2, 3), repeat=4) if quad(rho, v) < 0), None)
        if w is None:
            raise Refusal("no negative witness in [-2,2]^4")
        verts.append({"weights": [str(x) for x in f],
                      "rho": [[str(x) for x in r] for r in rho],
                      "negative_vector": list(w), "negative_value": str(quad(rho, w)),
                      "support_type": support_type(f, frames)})
    return {"rays": [list(r) for r in rays], "frames": [list(f) for f in frames],
            "supports_examined": examined, "vertex_count": len(verts), "vertices": verts}


def verify_cabello_146(cert):
    rays = check_rays([tuple(r) for r in cert["rays"]], 4)
    if rays != CABELLO_RAYS:
        raise Refusal("certificate rays are not the declared Cabello rays in the declared order")
    frames = [tuple(f) for f in cert["frames"]]
    check_frames(rays, frames, 4)
    if frames != orthogonal_frames(rays, 4):
        raise Refusal("frames are not all orthogonal 4-subsets of the rays")
    n, m = len(rays), len(frames)
    A = incidence(n, frames)
    if rank(A) != 9 or any(sum(A[k][r] for k in range(m)) != 2 for r in range(n)):
        raise Refusal("incidence is not rank 9 with every ray in two frames")
    listed = []
    for v in cert["vertices"]:
        f = tuple(parse_fraction(x) for x in v["weights"])
        if len(f) != n:
            raise Refusal("wrong number of weights")
        if min(f) < 0 or any(sum(f[r] for r in fr) != 1 for fr in frames):
            raise Refusal("listed point is not feasible")
        sup = [r for r in range(n) if f[r] != 0]
        if rank([[A[k][r] for r in sup] for k in range(m)]) != len(sup):
            raise Refusal("listed point is feasible but not basic (not a vertex)")
        if any((2 * x).denominator != 1 for x in f):
            raise Refusal("a vertex is not half-integral")
        listed.append(f)
    if len(set(listed)) != len(listed):
        raise Refusal("repeated vertex")
    by_bases, examined = enumerate_vertices_by_bases(rays, frames, comb(n, m))
    by_graph = enumerate_vertices_by_graph(rays, frames)
    if by_bases != by_graph:
        raise Refusal("the two enumerations disagree")
    if set(listed) != by_bases or cert["vertex_count"] != len(by_bases):
        raise Refusal("listed vertices differ from the fresh enumeration")
    if len(by_bases) != 146:
        raise Refusal(f"fresh enumeration gives {len(by_bases)} vertices, not 146")
    types = Counter(support_type(f, frames) for f in listed)
    no_unit = sum(c for t, c in types.items() if t.startswith("0e"))
    return {"vertices": len(listed), "supports_examined": examined,
            "support_types": dict(sorted(types.items())),
            "no_weight_one_ray": no_unit, "some_weight_one_ray": len(listed) - no_unit}


def verify_cabello_146_spectra(cert):
    rays = check_rays([tuple(r) for r in cert["rays"]], 4)
    if rays != CABELLO_RAYS or len(cert["vertices"]) != 146:
        raise Refusal("not the declared Cabello rays with 146 vertices")
    if rank(projector_rows(rays)[0]) != 10:
        raise Refusal("projectors do not span Sym_4")
    classes, spectral = Counter(), Counter()
    for v in cert["vertices"]:
        f = [parse_fraction(x) for x in v["weights"]]
        rho = tomography(rays, f)
        if [[str(x) for x in r] for r in rho] != v["rho"]:
            raise Refusal("listed representative differs from the reconstruction")
        if frame_function_of(rays, rho) != f or sum(rho[i][i] for i in range(4)) != 1:
            raise Refusal("representative does not reproduce the vertex")
        w = v["negative_vector"]
        if any(type(x) is not int for x in w) or quad(rho, w) >= 0:
            raise Refusal("negative witness does not give a negative value")
        if quad(rho, w) != Fraction(v["negative_value"]):
            raise Refusal("negative value misreported")
        if psd_status(rho) != "not_psd":
            raise Refusal("a vertex representative is PSD")
        cp = charpoly(rho)
        name = next((k for k, (c, _) in CHARPOLY_CLASSES.items()
                     if [Fraction(x) for x in c] == cp), None)
        if name is None:
            raise Refusal("characteristic polynomial outside the four classes")
        classes[name] += 1
        half, quarter = psd_status(shift(rho, Fraction(1, 2))), psd_status(shift(rho, Fraction(1, 4)))
        if half == "psd":
            spectral["at_minus_half"] += 1
        elif quarter == "pd":
            spectral["above_minus_quarter"] += 1
        else:
            raise Refusal("vertex outside both spectral classes")
    if dict(classes) != {k: m for k, (_, m) in CHARPOLY_CLASSES.items()}:
        raise Refusal(f"class multiplicities {dict(classes)}")
    if dict(spectral) != {"at_minus_half": 26, "above_minus_quarter": 120}:
        raise Refusal(f"spectral counts {dict(spectral)}")
    return {"charpoly_classes": dict(classes), "spectral": dict(spectral), "psd": 0}


# ------------------------------------------------------------------ case 3-5: QM-210
def _rref(M, p):
    """RREF over Q (p = 0) or F2 (p = 2); returns (reduced rows, pivot columns)."""
    m = [[(Fraction(x) if p == 0 else x % 2) for x in r] for r in M]
    pivots, rk = [], 0
    for col in range(len(m[0]) if m else 0):
        piv = next((r for r in range(rk, len(m)) if m[r][col] != 0), None)
        if piv is None:
            continue
        m[rk], m[piv] = m[piv], m[rk]
        if p == 0:
            m[rk] = [x / m[rk][col] for x in m[rk]]
        for r in range(len(m)):
            if r != rk and m[r][col] != 0:
                fac = m[r][col]
                m[r] = [(x - fac * y) if p == 0 else (x + y) % 2 for x, y in zip(m[r], m[rk])]
        pivots.append(col)
        rk += 1
    return m[:rk], pivots


def rank_certificate(M, p=0):
    """Builder side: an r x r submatrix (rows, cols) and a right-kernel basis of size n - r
    whose restriction to `kernel_cols` is the identity."""
    rows, cur = [], []
    for i, row in enumerate(M):
        if len(_rref(cur + [row], p)[1]) > len(cur):
            cur.append(row)
            rows.append(i)
    red, pivots = _rref(cur, p)
    n = len(M[0])
    free = [c for c in range(n) if c not in pivots]
    kernel = []
    for fc in free:
        v = [0] * n
        v[fc] = 1
        for i, pc in enumerate(pivots):
            v[pc] = -red[i][fc] if p == 0 else red[i][fc]
        kernel.append([str(x) for x in v])
    # columns of an invertible r x r minor: the pivot columns of the chosen rows
    return {"rows": rows, "cols": pivots, "kernel": kernel, "kernel_cols": free}


def det_exact(M):
    """Determinant over Q by Bareiss (entries scaled to integers first)."""
    n = len(M)
    if n == 0:
        return 1
    den = 1
    for r in M:
        for x in r:
            den = den * Fraction(x).denominator // gcd(den, Fraction(x).denominator)
    A = [[int(Fraction(x) * den) for x in r] for r in M]
    sign, prev = 1, 1
    for k in range(n):
        piv = next((i for i in range(k, n) if A[i][k]), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
            sign = -sign
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                A[i][j] = (A[i][j] * A[k][k] - A[i][k] * A[k][j]) // prev
        prev = A[k][k]
    d = Fraction(sign * A[n - 1][n - 1], den ** n)
    return d


def det_f2(M):
    """Determinant over F2 of a square matrix with entries 0 or 1 (elimination mod 2)."""
    m = [list(r) for r in M]
    n = len(m)
    for k in range(n):
        piv = next((i for i in range(k, n) if m[i][k]), None)
        if piv is None:
            return 0
        m[k], m[piv] = m[piv], m[k]
        for i in range(k + 1, n):
            if m[i][k]:
                m[i] = [(x + y) % 2 for x, y in zip(m[i], m[k])]
    return 1


def _bits(v, what):
    if not isinstance(v, (list, tuple)):
        raise Refusal(f"{what} is not a list")
    out = []
    for x in v:
        if type(x) is int and x in (0, 1):
            out.append(x)
        elif type(x) is str and x in ("0", "1"):
            out.append(int(x))
        else:
            raise Refusal(f"{what} entry {x!r} is not 0 or 1 (F2 certificate)")
    return out


def check_rank_certificate(M, cert, r, p=0):
    """Checker side: a nonzero r x r minor gives rank >= r; n - r independent kernel vectors
    give rank <= r. Over F2 (p = 2) every entry of M and of the kernel vectors must be 0 or 1
    and determinants and products are computed mod 2."""
    if not isinstance(cert, dict) or not all(k in cert for k in ("rows", "cols", "kernel",
                                                                  "kernel_cols")):
        raise Refusal("rank certificate has the wrong shape")
    rows, cols, kc = cert["rows"], cert["cols"], cert["kernel_cols"]
    n = len(M[0])
    for idx, bound in ((rows, len(M)), (cols, n), (kc, n)):
        if not isinstance(idx, list) or any(type(i) is not int or not 0 <= i < bound for i in idx):
            raise Refusal("rank certificate index out of range")
    if len(rows) != r or len(cols) != r or len(set(rows)) != r or len(set(cols)) != r:
        raise Refusal("rank certificate has the wrong size")
    if p == 2:
        M = [_bits(row, "matrix") for row in M]
        K = [_bits(v, "kernel vector") for v in cert["kernel"]]
    else:
        K = [[parse_fraction(x) for x in v] for v in cert["kernel"]]
    if len(K) != n - r or len(kc) != n - r or len(set(kc)) != n - r or any(len(v) != n for v in K):
        raise Refusal("kernel certificate has the wrong size")
    det = det_f2 if p == 2 else det_exact
    if r and det([[M[i][j] for j in cols] for i in rows]) == 0:
        raise Refusal("rank certificate minor is singular")
    for v in K:
        for row in M:
            s = sum(a * b for a, b in zip(row, v))
            if (s % 2 if p == 2 else s) != 0:
                raise Refusal("kernel vector is not in the kernel")
    if K and det([[v[j] for j in kc] for v in K]) == 0:
        raise Refusal("kernel vectors are not independent")


def frame_identity(rays, frames):
    eye = [[Fraction(int(i == j)) for j in range(4)] for i in range(4)]
    for f in frames:  # the projectors of each frame sum to the identity
        tot = [[sum(Fraction(rays[r][i] * rays[r][j], dot(rays[r], rays[r])) for r in f)
                for j in range(4)] for i in range(4)]
        if tot != eye:
            raise Refusal("projectors of a frame do not sum to I")


def nullity_row(rays, frames):
    rays = check_rays(rays, 4)
    check_frames(rays, frames, 4)
    frame_identity(rays, frames)
    A = incidence(len(rays), frames)
    P = projector_rows(rays)[0]
    rk, span = rank(A), rank(P)
    return {"rays": len(rays), "rank": rk, "dim_F": len(rays) - rk, "span": span,
            "dim_Q": span - 1, "nullity": len(rays) - rk - (span - 1),
            "rank_certificate": rank_certificate(A), "span_certificate": rank_certificate(P)}


def gleason_systems():
    out = {f"cabello_{k}": bases_system(PFP_CABELLO_BASES[:k]) for k in (3, 6, 9)}
    out["peres_24"] = bases_system(peres24_bases())
    out["cabello_tfqm_order"] = (CABELLO_RAYS, orthogonal_frames(CABELLO_RAYS, 4))
    return out


def build_gleason_nullity():
    table = {k: nullity_row(*v) for k, v in gleason_systems().items()}
    table["peres_24"]["bases"] = len(gleason_systems()["peres_24"][1])
    return table


GLEASON_EXPECTED = {"cabello_3": (10, 3, 7, 8, 7), "cabello_6": (15, 6, 9, 10, 9),
                    "cabello_9": (18, 9, 9, 10, 9), "peres_24": (24, 15, 9, 10, 9),
                    "cabello_tfqm_order": (18, 9, 9, 10, 9)}


def verify_gleason_nullity(table):
    """Rebuilds the matrices from the declared bases and checks the supplied rank
    certificates; the builder is not called."""
    if not isinstance(table, dict):
        raise Refusal("nullity table has the wrong shape")
    for k, (rays, frames) in gleason_systems().items():
        r, exp = table.get(k), GLEASON_EXPECTED[k]
        if not isinstance(r, dict) or not all(x in r for x in ("rays", "rank", "dim_F", "span",
                                                              "dim_Q", "nullity")):
            raise Refusal(f"{k}: row has the wrong shape")
        rays = check_rays(rays, 4)
        check_frames(rays, frames, 4)
        frame_identity(rays, frames)
        if (r["rays"], r["rank"], r["dim_F"], r["span"], r["dim_Q"]) != exp or r["nullity"] \
                or len(rays) != exp[0] or r["dim_F"] != len(rays) - r["rank"] \
                or r["dim_Q"] != r["span"] - 1:
            raise Refusal(f"{k}: {r}")
        check_rank_certificate(incidence(len(rays), frames), r["rank_certificate"], r["rank"])
        check_rank_certificate(projector_rows(rays)[0], r["span_certificate"], r["span"])
    if len(gleason_systems()["peres_24"][1]) != 24 or table["peres_24"]["bases"] != 24:
        raise Refusal("Peres set does not have 24 bases")
    return {k: (v["rays"], v["rank"], v["dim_F"], v["span"], v["nullity"]) for k, v in table.items()}


def exact_one_solution(n, frames):
    """A {0,1} vector with exactly one 1 per frame, or None (plain backtracking)."""
    A = [None] * n

    def ok():
        for f in frames:
            vals = [A[r] for r in f]
            if vals.count(1) > 1 or (None not in vals and vals.count(1) != 1):
                return False
        return True

    def rec(i):
        if not ok():
            return False
        if i == n:
            return True
        for v in (0, 1):
            A[i] = v
            if rec(i + 1):
                return True
        A[i] = None
        return False
    return list(A) if rec(0) else None


def f2_certificate(M):
    """Builder side: rank certificate over F2 and y with y M = 0, y . 1 = 1 (mod 2)."""
    cert = rank_certificate(M, 2)
    T = [list(c) for c in zip(*M)]  # left kernel of M = right kernel of M^T
    for v in rank_certificate(T, 2)["kernel"]:
        y = [int(x) % 2 for x in v]
        if sum(y) % 2 == 1:
            cert["inconsistency"] = y
            break
    return cert


def build_f2_parity():
    out = {}
    for name, bases in (("cabello", PFP_CABELLO_BASES), ("peres_24", peres24_bases())):
        rays, frames = bases_system(bases)
        M = incidence(len(rays), frames)
        out[name] = dict(f2_certificate(M), rank_aug=f2_system(M, [1] * len(frames)))
    out["cabello_prefix_solutions"] = {}
    for k in range(1, 9):
        r, f = bases_system(PFP_CABELLO_BASES[:k])
        out["cabello_prefix_solutions"][k] = exact_one_solution(len(r), f)
    return out


def verify_f2_parity(cert):
    """Checks the rank and inconsistency certificates against matrices rebuilt from the
    declared bases. An inconsistency vector y (y M = 0, y . 1 = 1 mod 2) gives augmented rank
    = rank + 1 and rules out any {0,1} solution with one 1 per basis."""
    for name, bases, rk in (("cabello", PFP_CABELLO_BASES, 8), ("peres_24", peres24_bases(), 14)):
        rays, frames = bases_system(bases)
        M = incidence(len(rays), frames)
        c = cert.get(name) if isinstance(cert, dict) else None
        if not isinstance(c, dict):
            raise Refusal(f"{name}: certificate has the wrong shape")
        check_rank_certificate(M, c, rk, 2)
        y = c.get("inconsistency")
        if y is None or len(y) != len(M) or any(x not in (0, 1) for x in y):
            raise Refusal(f"{name}: no inconsistency vector")
        if any(sum(y[i] * M[i][j] for i in range(len(M))) % 2 for j in range(len(M[0]))) \
                or sum(y) % 2 != 1:
            raise Refusal(f"{name}: inconsistency vector fails")
    pre = cert.get("cabello_prefix_solutions")
    if not isinstance(pre, dict):
        raise Refusal("prefix solutions have the wrong shape")
    for k in range(1, 9):
        sol = pre.get(k, pre.get(str(k)))
        r, f = bases_system(PFP_CABELLO_BASES[:k])
        if sol is None or len(sol) != len(r) or any(x not in (0, 1) for x in sol) or \
                any(sum(sol[i] for i in fr) != 1 for fr in f):
            raise Refusal(f"prefix {k}: no valid two-valued solution")
    return {"cabello_rank_aug": (8, 9), "peres_rank_aug": (14, 15), "prefixes_1_to_8": "solved"}


RHO2 = [[Fraction(0), Fraction(-1, 4), Fraction(0), Fraction(0)],
        [Fraction(-1, 4), Fraction(1, 2), Fraction(0), Fraction(1, 4)],
        [Fraction(0), Fraction(0), Fraction(1, 2), Fraction(0)],
        [Fraction(0), Fraction(1, 4), Fraction(0), Fraction(0)]]


def verify_rho2(rho, neg=(2, 1, 0, 0)):
    for r in rho:
        for x in r:
            _exact(x)
    if any(rho[i][j] != rho[j][i] for i in range(4) for j in range(4)):
        raise Refusal("not symmetric")
    if sum(rho[i][i] for i in range(4)) != 1:
        raise Refusal("trace is not 1")
    mins = {}
    for name, (rays, frames) in (("cabello", bases_system(PFP_CABELLO_BASES)),
                                 ("peres_24", bases_system(peres24_bases()))):
        vals = frame_function_of(rays, rho)
        if any(sum(vals[i] for i in f) != 1 for f in frames):
            raise Refusal("frame identity fails")
        mins[name] = min(vals)
        if mins[name] < 0:
            raise Refusal(f"negative on a declared {name} ray")
    minor = rho[0][0] * rho[1][1] - rho[0][1] * rho[1][0]
    val = quad(rho, neg)
    if val >= 0 or psd_status(rho) != "not_psd":
        raise Refusal("no negative direction: the claimed gap witness is not a gap")
    return {"min_on_cabello": str(mins["cabello"]), "min_on_peres": str(mins["peres_24"]),
            "minor_2x2": str(minor), "value_at_(2,1,0,0)": str(val)}


# ------------------------------------------------------------------ case 6-7: Peres 33
def quadratic_rays(d, extended):
    """The seed list of the TFQM engine (kochen_specker.rs build_quadratic_seeds), deduplicated
    up to proportionality, over Q(sqrt d); seeds are coefficient pairs (a, b) = a + b sqrt d."""
    o, one, minus, root, mroot = (0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)
    seeds = [[one, o, o], [o, one, o], [o, o, one]]
    for s in (one, minus):
        seeds += [[s, one, o], [s, o, one], [o, s, one]]
    for s in (root, mroot):
        seeds += [[o, one, s], [o, s, one], [one, o, s], [s, o, one], [one, s, o], [s, one, o]]
    for sx in (one, minus):
        for sy in (one, minus):
            if extended:
                seeds.append([sx, sy, one])
            seeds += [[sx, sy, root], [sx, root, sy], [root, sx, sy]]
    if extended:
        for s in (root, mroot):
            seeds += [[one, s, s], [s, one, s], [s, s, one]]
    rays = []
    for s in seeds:
        r = [QS(a, b, d) for a, b in s]
        if not any(all((r[i] * u[j] - r[j] * u[i]).is_zero() for i, j in ((0, 1), (0, 2), (1, 2)))
                   for u in rays):
            rays.append(r)
    return rays


def qdot(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def ks_system(rays):
    n = len(rays)
    pairs = [(i, j) for i, j in combinations(range(n), 2) if qdot(rays[i], rays[j]).is_zero()]
    pset = set(pairs)
    triads = [t for t in combinations(range(n), 3)
              if all(p in pset for p in combinations(t, 2))]
    return pairs, triads


def ks_propagate(A, pairs, triads):
    """Checker propagation (fixpoint scan): False on conflict. Exactly one per triad, at most
    one per pair."""
    changed = True
    while changed:
        changed = False
        for i, j in pairs:
            if A.get(i) == 1 and A.get(j) == 1:
                return False
            for x, y in ((i, j), (j, i)):
                if A.get(x) == 1 and y not in A:
                    A[y] = 0
                    changed = True
        for t in triads:
            vals = [A.get(x) for x in t]
            if vals.count(1) > 1 or vals.count(0) == 3:
                return False
            if vals.count(0) == 2 and None in vals:
                A[t[vals.index(None)]] = 1
                changed = True
            elif vals.count(1) == 1 and None in vals:
                for x in t:
                    if x not in A:
                        A[x] = 0
                changed = True
    return True


def refutation_tree(n, pairs, triads):
    """Solver side: DPLL with its own queue propagation and lookahead branching."""
    adj = [[] for _ in range(n)]
    for i, j in pairs:
        adj[i].append(j)
        adj[j].append(i)
    occ = [[] for _ in range(n)]
    for k, t in enumerate(triads):
        for x in t:
            occ[x].append(k)

    def prop(A):
        q = [x for x in A]
        while q:
            x = q.pop()
            if A[x] == 1:
                for y in adj[x]:
                    if A.get(y) == 1:
                        return False
                    if y not in A:
                        A[y] = 0
                        q.append(y)
            for k in occ[x]:
                vals = [A.get(y) for y in triads[k]]
                if vals.count(1) > 1 or vals.count(0) == 3:
                    return False
                if vals.count(0) == 2 and None in vals:
                    y = triads[k][vals.index(None)]
                    A[y] = 1
                    q.append(y)
                elif vals.count(1) == 1:
                    for y in triads[k]:
                        if y not in A:
                            A[y] = 0
                            q.append(y)
        return True

    def rec(A):
        if not prop(A):
            return {"leaf": True}
        free = [x for x in range(n) if x not in A]
        if not free:
            raise Refusal("satisfiable: an assignment exists")
        best = None
        for x in free:
            score = 0
            for v in (0, 1):
                B = dict(A)
                B[x] = v
                score += 1000 if not prop(B) else len(B)
            if best is None or score > best[0]:
                best = (score, x)
        x = best[1]
        out = {"var": x}
        for v in (0, 1):
            B = dict(A)
            B[x] = v
            out[str(v)] = rec(B)
        return out
    return rec({})


def verify_refutation(n, pairs, triads, tree, path=None):
    """Every node: propagation of the path's decisions; leaves must close by a conflict;
    internal nodes branch on both values of a variable not yet fixed."""
    path = path or {}
    A = dict(path)
    closed = not ks_propagate(A, pairs, triads)
    if tree.get("leaf"):
        if not closed:
            raise Refusal("open leaf in refutation tree")
        return 1
    x = tree.get("var")
    if type(x) is not int or not 0 <= x < n or x in path:
        raise Refusal("bad branching variable")
    return sum(verify_refutation(n, pairs, triads, tree[str(v)], {**path, x: v})
               for v in (0, 1))


def find_assignment(n, pairs, triads):
    def rec(A):
        if not ks_propagate(A, pairs, triads):
            return None
        free = [x for x in range(n) if x not in A]
        if not free:
            return A
        for v in (1, 0):
            B = dict(A)
            B[free[0]] = v
            r = rec(B)
            if r is not None:
                return r
        return None
    A = rec({})
    return None if A is None else [A[i] for i in range(n)]


def verify_assignment(sol, n, pairs, triads):
    if sol is None or len(sol) != n or any(x not in (0, 1) for x in sol):
        raise Refusal("not a {0,1} assignment")
    if any(sol[i] + sol[j] > 1 for i, j in pairs) or any(sum(sol[x] for x in t) != 1 for t in triads):
        raise Refusal("assignment violates a constraint")


def build_peres33():
    rays = quadratic_rays(2, False)
    pairs, triads = ks_system(rays)
    c12 = quadratic_rays(3, True)[:40]
    p12, t12 = ks_system(c12)
    return {"rays": len(rays), "pairs": pairs, "triads": triads,
            "tree": refutation_tree(len(rays), pairs, triads),
            "triads_only_assignment": find_assignment(len(rays), [], triads),
            "conductor12": {"rays": len(c12), "pairs": len(p12), "triads": len(t12),
                            "assignment": find_assignment(len(c12), p12, t12)}}


def verify_peres33(cert):
    rays = quadratic_rays(2, False)
    pairs, triads = ks_system(rays)
    if (len(rays), len(pairs), len(triads)) != (33, 72, 16):
        raise Refusal("Peres counts differ from 33/72/16")
    if [tuple(p) for p in cert["pairs"]] != pairs or [tuple(t) for t in cert["triads"]] != triads:
        raise Refusal("certificate constraints differ from the recomputed ones")
    leaves = verify_refutation(33, pairs, triads, cert["tree"])
    verify_assignment(cert["triads_only_assignment"], 33, [], triads)
    c12 = quadratic_rays(3, True)[:40]
    p12, t12 = ks_system(c12)
    verify_assignment(cert["conductor12"]["assignment"], len(c12), p12, t12)
    return {"rays": 33, "pairs": 72, "triads": 16, "refutation_leaves": leaves,
            "triads_only": "colourable",
            "conductor12_first40": f"{len(p12)} pairs, {len(t12)} triads, colourable"}


def build_clifton_kent():
    rays = quadratic_rays(2, False)
    pairs, triads = ks_system(rays)
    n = len(rays)
    A = incidence(n, triads)
    qrows = []
    forms = [lambda r: r[0] * r[0] - r[1] * r[1], lambda r: r[1] * r[1] - r[2] * r[2],
             lambda r: r[0] * r[1], lambda r: r[0] * r[2], lambda r: r[1] * r[2]]
    for form in forms:
        vals = [form(r) / qdot(r, r) for r in rays]
        qrows += [[v.a for v in vals], [v.b for v in vals]]
    z = kernel_basis([list(map(Fraction, row)) for row in A] + qrows, n)[0]
    scale = Fraction(1, 10) / max(abs(x) for x in z)
    f = [Fraction(1, 3) + x * scale for x in z]
    return {"f": [str(x) for x in f]}


def verify_clifton_kent(cert):
    rays = quadratic_rays(2, False)
    pairs, triads = ks_system(rays)
    n = len(rays)
    A = incidence(n, triads)
    rk = rank(A)
    span = rank([[r[i] * r[j] * (1 if i == j else 2) / qdot(r, r) for i in range(3)
                  for j in range(i, 3)] for r in rays])
    if (rk, n - rk, span - 1, n - rk - span + 1) != (16, 17, 5, 12):
        raise Refusal("rank table differs from 16/17/5/12")
    f = [Fraction(x) for x in cert["f"]]
    if len(f) != n or any(sum(f[x] for x in t) != 1 for t in triads):
        raise Refusal("f does not sum to 1 on every triad")
    z = [x - Fraction(1, 3) for x in f]
    if all(x == 0 for x in z):
        raise Refusal("residual is zero")
    forms = [lambda r: r[0] * r[0] - r[1] * r[1], lambda r: r[1] * r[1] - r[2] * r[2],
             lambda r: r[0] * r[1], lambda r: r[0] * r[2], lambda r: r[1] * r[2]]
    for form in forms:
        vals = [form(r) / qdot(r, r) for r in rays]
        if sum(z[k] * vals[k].a for k in range(n)) != 0 or \
                sum(z[k] * vals[k].b for k in range(n)) != 0:
            raise Refusal("residual not orthogonal to a trace-free quadratic row")
    return {"rank": rk, "dim_F": n - rk, "trace_one_dim": span - 1, "excess": n - rk - span + 1,
            "min": str(min(f)), "max": str(max(f))}


# ------------------------------------------------------------------ case 8: Q^3, 49 rays
def prim3(v):
    g = gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))
    v = tuple(x // g for x in v)
    return v if [x for x in v if x][0] > 0 else tuple(-x for x in v)


def cross(a, b):
    return (a[1] * b[2] - a[2] * b[1], a[2] * b[0] - a[0] * b[2], a[0] * b[1] - a[1] * b[0])


def q3_instance():
    rays = [v for v in product(range(-2, 3), repeat=3)
            if any(v) and gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2])) == 1
            and [x for x in v if x][0] > 0]
    pairs = [(i, j) for i, j in combinations(range(len(rays)), 2) if dot(rays[i], rays[j]) == 0]
    triples = orthogonal_frames(rays, 3)
    vecs, idx, frames = list(rays), {v: i for i, v in enumerate(rays)}, set()
    for i, j in pairs:
        w = prim3(cross(rays[i], rays[j]))
        if w not in idx:
            idx[w] = len(vecs)
            vecs.append(w)
        frames.add(tuple(sorted((i, j, idx[w]))))
    return rays, pairs, triples, vecs, sorted(frames)


# The deletion-minimal core, as integer vectors (the same data as KochenSpeckerCore.lean).
Q3_CORE = [
    ((0, 0, 1), (1, -1, 0), (1, 1, 0)), ((1, -1, 0), (1, 1, -2), (1, 1, 1)),
    ((0, 1, -1), (1, -1, -1), (2, 1, 1)), ((1, 0, -2), (2, -1, 1), (2, 5, 1)),
    ((0, 1, -2), (0, 2, 1), (1, 0, 0)), ((0, 2, -1), (1, 1, 2), (5, -1, -2)),
    ((0, 1, -2), (1, 2, 1), (5, -2, -1)), ((0, 1, -2), (1, -2, -1), (5, 2, 1)),
    ((0, 2, -1), (2, -1, -2), (5, 2, 4)), ((1, -1, 1), (1, 0, -1), (1, 2, 1)),
    ((1, 1, -2), (2, 0, 1), (1, -5, -2)), ((0, 1, -1), (0, 1, 1), (1, 0, 0)),
    ((0, 1, 1), (1, -1, 1), (2, 1, -1)), ((1, -1, -2), (2, 0, 1), (1, 5, -2)),
    ((0, 1, 1), (1, -2, 2), (4, 1, -1)), ((1, 1, 2), (2, 0, -1), (1, -5, 2)),
    ((1, 0, -2), (2, 1, 1), (2, -5, 1)), ((1, 0, 2), (2, -1, -1), (2, 5, -1)),
    ((1, -1, -1), (1, -1, 2), (1, 1, 0)), ((0, 1, 0), (1, 0, -2), (2, 0, 1)),
    ((0, 0, 1), (0, 1, 0), (1, 0, 0)), ((0, 1, 0), (1, 0, 2), (2, 0, -1)),
    ((0, 1, 1), (1, 1, -1), (2, -1, 1)), ((1, -2, 2), (2, -1, -2), (2, 2, 1)),
    ((0, 2, 1), (1, 1, -2), (5, -1, 2)), ((1, -1, 0), (1, 1, -1), (1, 1, 2)),
    ((1, -1, -2), (1, -1, 1), (1, 1, 0)), ((1, -1, 0), (2, 2, 1), (1, 1, -4)),
    ((1, -2, 1), (1, 0, -1), (1, 1, 1)), ((1, -1, -1), (1, 0, 1), (1, 2, -1)),
    ((0, 1, -1), (1, 1, 1), (2, -1, -1)), ((1, 0, 2), (2, 1, -1), (2, -5, -1)),
    ((0, 1, 2), (0, 2, -1), (1, 0, 0)), ((0, 1, 2), (1, -2, 1), (5, 2, -1)),
    ((1, -2, -1), (1, 0, 1), (1, 1, -1)), ((0, 2, 1), (1, -1, 2), (5, 1, -2)),
    ((1, -1, 2), (2, 0, -1), (1, 5, 2)), ((0, 1, 0), (1, 0, -1), (1, 0, 1)),
    ((0, 1, 2), (1, 2, -1), (5, -2, 1)),
]


def _lean_core():
    """Parse the r-definitions and coreFrames of the Lean module (integer data only)."""
    if not LEAN_CORE.exists():
        raise Refusal("lean4/WitnessedDifference/KochenSpeckerCore.lean is missing")
    text = LEAN_CORE.read_text(encoding="utf-8")
    defs = {m.group(1): tuple(int(x) for x in m.group(2).split(","))
            for m in re.finditer(r"^def (r\d+) : V3 := ⟨([^⟩]*)⟩", text, re.M)}
    block = text.split("def coreFrames : List Frame :=", 1)[1].split("theorem", 1)[0]
    frames = [tuple(defs[x.strip()] for x in m.group(1).split(","))
              for m in re.finditer(r"\(([^()]*)\)", block)]
    wblock = text.split("def coreWitness : List (List V3) :=", 1)[1].split("theorem", 1)[0]
    wits = [[defs[x.strip()] for x in m.group(1).split(",") if x.strip()]
            for m in re.finditer(r"\[([^\[\]]*)\]", wblock)]
    return frames, wits


def frame_tree(nv, frames):
    """Refutation tree for exact-one frame constraints (pairs empty)."""
    return refutation_tree(nv, [], frames)


def build_q3():
    rays, pairs, triples, vecs, frames = q3_instance()
    core_frames = Q3_CORE
    core_vecs = sorted({v for f in core_frames for v in f})
    ci = {v: i for i, v in enumerate(core_vecs)}
    cf = [tuple(ci[v] for v in f) for f in core_frames]
    return {"rays": len(rays), "pairs": len(pairs), "triples": len(triples),
            "vectors": len(vecs), "frames": [list(f) for f in frames],
            "tree": frame_tree(len(vecs), frames),
            "triples_only_assignment": find_assignment(len(rays), [], triples),
            "pairs_only_assignment": [0] * len(rays),
            "core": {"vectors": [list(v) for v in core_vecs], "frames": [list(f) for f in cf],
                     "tree": frame_tree(len(core_vecs), cf),
                     "drop_witness_ones": [
                         [i for i, x in enumerate(find_assignment(
                             len(core_vecs), [], [f for j, f in enumerate(cf) if j != k])) if x]
                         for k in range(len(cf))]}}


def verify_q3(cert):
    rays, pairs, triples, vecs, frames = q3_instance()
    if (len(rays), len(pairs), len(triples), len(vecs), len(frames)) != (49, 138, 26, 109, 86):
        raise Refusal("instance counts differ from 49/138/26/109/86")
    if [tuple(f) for f in cert["frames"]] != frames:
        raise Refusal("frames differ from the recomputed ones")
    for f in frames:
        if any(dot(vecs[a], vecs[b]) for a, b in combinations(f, 2)):
            raise Refusal("a frame is not orthogonal")
    leaves = verify_refutation(len(vecs), [], frames, cert["tree"])
    verify_assignment(cert["triples_only_assignment"], 49, [], triples)
    z = cert["pairs_only_assignment"]
    if len(z) != 49 or any(z[i] + z[j] > 1 for i, j in pairs):
        raise Refusal("pairs-only assignment fails")
    core = cert["core"]
    cv = [tuple(v) for v in core["vectors"]]
    cf = [tuple(f) for f in core["frames"]]
    for v in cv:
        if any(type(x) is not int for x in v):
            raise Refusal("core vector entry is not an int")
    vset = {v: i for i, v in enumerate(vecs)}
    fset = set(frames)
    for f in cf:
        if any(dot(cv[a], cv[b]) for a, b in combinations(f, 2)):
            raise Refusal("a core frame is not orthogonal")
        if tuple(sorted(vset.get(cv[x], -1) for x in f)) not in fset:
            raise Refusal("a core frame is not a frame of the instance")
    core_leaves = verify_refutation(len(cv), [], cf, core["tree"])
    if len(core["drop_witness_ones"]) != len(cf):
        raise Refusal("one witness per core frame is required")
    for k, ones in enumerate(core["drop_witness_ones"]):
        sol = [1 if i in ones else 0 for i in range(len(cv))]
        rest = [f for j, f in enumerate(cf) if j != k]
        if any(sum(sol[x] for x in f) != 1 for f in rest):
            raise Refusal(f"drop witness {k} fails")
    if [tuple(cv[x] for x in f) for f in cf] != Q3_CORE:
        raise Refusal("core differs from the embedded core data")
    if _lean_core()[0] != Q3_CORE:
        raise Refusal("core differs from the Lean module")
    return {"rays": 49, "pairs": 138, "triples": 26, "vectors": 109, "frames": 86,
            "refutation_leaves": leaves, "core_vectors": len(cv), "core_frames": len(cf),
            "core_leaves": core_leaves, "deletion_minimal": True}


# ------------------------------------------------------------------ driver
def build_all():
    c146 = build_cabello_146()
    return {"cabello_146": c146, "gleason_nullity": build_gleason_nullity(),
            "f2_parity": build_f2_parity(), "peres33": build_peres33(),
            "clifton_kent": build_clifton_kent(), "q3_49": build_q3()}


def run_cases(certs=None):
    certs = certs or build_all()
    results = []

    def case(name, fn, expect_refusal=False):
        try:
            detail = fn()
            ok = not expect_refusal
        except Refusal as e:
            detail, ok = f"refused: {e}", expect_refusal
        results.append({"case": name, "ok": ok, "valid": not expect_refusal,
                        "detail": detail if isinstance(detail, (str, dict)) else str(detail)})

    c = certs
    case("cabello_146", lambda: verify_cabello_146(c["cabello_146"]))
    case("cabello_146_spectra", lambda: verify_cabello_146_spectra(c["cabello_146"]))
    case("gleason_nullity", lambda: verify_gleason_nullity(c["gleason_nullity"]))
    case("f2_parity", lambda: verify_f2_parity(c["f2_parity"]))
    case("rho2_gap", lambda: verify_rho2(RHO2))
    case("clifton_kent_peres33", lambda: verify_clifton_kent(c["clifton_kent"]))
    case("peres33_ks", lambda: verify_peres33(c["peres33"]))
    case("q3_49", lambda: verify_q3(c["q3_49"]))

    # adversarial controls
    def dropped():
        t = copy.deepcopy(c["cabello_146"])
        t["vertices"].pop()
        t["vertex_count"] -= 1
        return verify_cabello_146(t)

    def nonbasic():
        t = copy.deepcopy(c["cabello_146"])
        a, b = (list(map(Fraction, t["vertices"][k]["weights"])) for k in (0, 1))
        t["vertices"][0]["weights"] = [str((x + y) / 2) for x, y in zip(a, b)]
        return verify_cabello_146(t)

    def reordered_rays():
        t = copy.deepcopy(c["cabello_146"])
        perm = list(range(17, -1, -1))
        t["rays"] = [t["rays"][i] for i in perm]
        t["frames"] = [list(f) for f in orthogonal_frames([tuple(r) for r in t["rays"]], 4)]
        for v in t["vertices"]:
            v["weights"] = [v["weights"][i] for i in perm]
        return verify_cabello_146(t)

    def forged_rank_certificate():
        t = copy.deepcopy(c["gleason_nullity"])
        t["peres_24"]["rank_certificate"]["kernel"][0][0] = "7"
        return verify_gleason_nullity(t)

    def forged_inconsistency():
        t = copy.deepcopy(c["f2_parity"])
        t["cabello"]["inconsistency"] = [1] + [0] * (len(t["cabello"]["inconsistency"]) - 1)
        return verify_f2_parity(t)

    def fractional_f2_kernel():
        cert = {"rows": [], "cols": [], "kernel": [["1/3", "5/3"], ["1", "1"]],
                "kernel_cols": [0, 1]}
        return check_rank_certificate([[1, 1]], cert, 0, 2)

    def peres24_f2_rank13():
        # a rank-13 claim for the Peres-24 incidence (true F2 rank 14): drop one pivot from
        # the minor and add a rational kernel vector scaled by 1/3
        t = copy.deepcopy(c["f2_parity"])
        rays, frames = bases_system(peres24_bases())
        A = incidence(len(rays), frames)
        pc = t["peres_24"]
        drop = next(i for i in range(14) if det_f2(
            [[A[a][b] for b in [x for j, x in enumerate(pc["cols"]) if j != i]]
             for a in [x for j, x in enumerate(pc["rows"]) if j != i]]))
        u = kernel_basis(A, len(A[0]))[0]
        pc["kernel"].append([str(x / 3) for x in u])
        pc["kernel_cols"].append(pc["cols"][drop])
        pc["rows"] = [x for j, x in enumerate(pc["rows"]) if j != drop]
        pc["cols"] = [x for j, x in enumerate(pc["cols"]) if j != drop]
        return check_rank_certificate(A, pc, 13, 2)

    def old_shape_f2():
        t = copy.deepcopy(c["f2_parity"])
        t["cabello"] = (8, 9)
        return verify_f2_parity(t)

    def forged_witness():
        t = copy.deepcopy(c["cabello_146"])
        t["vertices"][0]["negative_vector"] = [0, 0, 0, 0]
        return verify_cabello_146_spectra(t)

    def bad_frame():
        t = copy.deepcopy(c["cabello_146"])
        t["frames"][0] = [0, 1, 2, 3]
        return verify_cabello_146(t)

    def float_entry():
        return verify_rho2([[0.0 if (i, j) == (0, 0) else x for j, x in enumerate(r)]
                            for i, r in enumerate(RHO2)])

    def low_budget():
        return enumerate_vertices_by_bases(CABELLO_RAYS, orthogonal_frames(CABELLO_RAYS, 4), 1000)

    def psd_claim():
        return verify_rho2([[Fraction(int(i == j), 4) for j in range(4)] for i in range(4)])

    def open_leaf():
        t = copy.deepcopy(c["peres33"])
        t["tree"] = {"leaf": True}
        return verify_peres33(t)

    def forged_core_witness():
        t = copy.deepcopy(c["q3_49"])
        w = t["core"]["drop_witness_ones"]
        w[0] = w[1]
        return verify_q3(t)

    def quadratic_as_residual():
        # a genuine quadratic frame function, 1/3 + (x^2 - y^2) / (10 |r|^2), presented as
        # the non-quadratic witness; its values are rational on the Peres rays
        rays = quadratic_rays(2, False)
        vals = [Fraction(1, 3) + ((r[0] * r[0] - r[1] * r[1]) / (10 * qdot(r, r))).a
                for r in rays]
        if any(((r[0] * r[0] - r[1] * r[1]) / qdot(r, r)).b for r in rays):
            raise ArithmeticError("x^2 - y^2 over |r|^2 is not rational on a Peres ray")
        return verify_clifton_kent({"f": [str(x) for x in vals]})

    case("refuse_dropped_vertex", dropped, True)
    case("refuse_reordered_rays", reordered_rays, True)
    case("refuse_forged_rank_certificate", forged_rank_certificate, True)
    case("refuse_forged_inconsistency_vector", forged_inconsistency, True)
    case("refuse_fractional_f2_kernel", fractional_f2_kernel, True)
    case("refuse_peres24_f2_rank_13", peres24_f2_rank13, True)
    case("refuse_old_shape_f2_certificate", old_shape_f2, True)
    case("refuse_nonbasic_point", nonbasic, True)
    case("refuse_forged_negative_witness", forged_witness, True)
    case("refuse_nonorthogonal_frame", bad_frame, True)
    case("refuse_float_entry", float_entry, True)
    case("refuse_low_budget", low_budget, True)
    case("refuse_psd_gap_claim", psd_claim, True)
    case("refuse_open_leaf", open_leaf, True)
    case("refuse_forged_core_witness", forged_core_witness, True)
    case("refuse_quadratic_as_residual", quadratic_as_residual, True)
    return results


def main(argv=None):
    ap = argparse.ArgumentParser()
    ap.add_argument("--json", action="store_true")
    ap.add_argument("--certificates", type=Path)
    args = ap.parse_args(argv)
    certs = build_all()
    results = run_cases(certs)
    if args.certificates:
        args.certificates.write_text(json.dumps(certs, indent=1, default=str) + "\n",
                                     encoding="utf-8")
    ok = all(r["ok"] for r in results)
    nv = sum(r["valid"] for r in results)
    if args.json:
        print(json.dumps({"ok": ok, "cases": results}, indent=1, default=str))
    else:
        for r in results:
            print(("ok   " if r["ok"] else "FAIL ") + r["case"] + ": " + json.dumps(r["detail"], default=str))
        print(f"{sum(r['ok'] for r in results)}/{len(results)} cases ok "
              f"({nv} valid accepted, {len(results) - nv} adversarial refused)")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
