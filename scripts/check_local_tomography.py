#!/usr/bin/env python3
"""Exact checks for local tomography and tensor composition (the census and count
results that accompany lean4/WitnessedDifference/LocalTomographyTensor.lean). Every figure
is FINITE_COMPUTATION over int and fractions.Fraction; no floats are accepted.

Sources (read-only references at pinned revisions; reconstructed from the stated claims,
no legacy module is imported and nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/rust/src/finite_probability/complex_selection.rs (`dimension`, `span_report`, the
  Y (x) Y witness), code/python/src/qm/complex_selection.py (`span_census`, `witness`),
  code/python/src/qm/axiom_selection.py (`evaluate_local_tomography`),
  code/python/src/qm/tensor_composition.py and code/python/tests/test_tensor_composition.py
  (fiducial projectors, controlled shift, partial transpose, twisted and dephased gates,
  calibration tables), code/python/src/qm/higher_entangle.py (`tiles_upb_certificate`),
  dag/derivations/27_tensor_composition/tfq_0410_tensor_tomographic_coordinates.md and
  tfq_0413_tensor_assumption_countermodels.md (the hidden doubled coordinates),
  dag/derivations/08_l1_to_l2/sources/w5_8_fail_conditions.yaml (FC-W58-LT3, FC-W58-LT-D3),
  dag/derivations/27_tensor_composition/sources/qm_071_entanglement_as_a_separability_obstruction.md.
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_quantum_physics/src/operational_axiom_selection.rs
  (LocalTomographyDimensions), code/rust/core_quantum_physics/src/composition_tomography.rs
  (rebit pair I/4 +- Delta/8, projector (I + Delta)/2, skew-skew deficiency),
  code/rust/tests/core_quantum_physics/foundations/descent_census.rs.

What is computed (each a named case below):
1. counts: K_d(n) = n + d*C(n,2); the identity 4(K_d(nm) - K_d(n)K_d(m)) =
   d(2-d)nm(n-1)(m-1) for d in 0..7, n, m in 1..6; equality exactly when d in {0, 2} or a
   factor is 1. The party table for local dimension 2..5 and 2..3 parties (classical d,
   real d(d+1)/2, complex d^2, quaternionic d(2d-1)); the legacy figures 16=16, 9 vs 10,
   64=64, 27 vs 36, 216 vs 120, 81=81, 36 vs 45, 225 vs 153 are recomputed. Two real
   qutrits: K_1(9) = 45 = K_1(3)^2 + C(3,2)^2 = 36 + 9 (the real deficit).
2. spans: rank of the Kronecker products of local Hermitian bases over R, C, H (2 x 2
   local), raw and Hermitian-projected; (local, joint, raw, projected, non-Hermitian) =
   (3,10,9,9,0), (4,16,16,16,0), (6,28,31,28,6) are recomputed, not declared.
3. real witness: Delta = Y (x) Y, rho+- = (I +- Delta)/4 (principal minors >= 0, Gram
   certificate), equal on all nine products of the real symmetric basis, +-1 on Delta;
   P = (I + Delta)/2 separates 1/0; the PFP pair I/4 +- Delta/8 gives 3/4, 1/4; the
   orthogonal complement of the product span inside Sym_4 is one-dimensional.
4. fiducials: the d^2 fiducial projectors over Q(i) are trace-one idempotents of real rank
   d^2 (d = 1..4); their products have real rank (nm)^2 for (1,3), (2,2), (2,3), (3,2).
5. tomographic basis: the 16 two-qubit product projectors have a nonsingular 16 x 16
   coordinate matrix and a nonsingular 16 x 16 trace-pairing (Gram) matrix.
6. gates: the controlled shift is a unitary permutation for (1,1), (1,3), (2,2), (2,3),
   (3,2), (3,5) with the stated action, prepares declared Schmidt coefficients; the Bell
   partial transpose is SWAP/2 with <01-10|W|01-10> = -1; C^dag W C is -1 on |-,1>; the
   twisted and dephased gates agree with C on classical inputs and are separated by the full
   calibration table (|+i><+i| (x) |+i><+i|: 0 vs 1/2; |+><+| (x) |+><+|: 1/2 vs 1/4).
7. witness: F = I/2 - rho_B gives -1/2 on rho_B and 0 on rho_C (the legacy note's 1/4 is
   wrong); both states give the table (1/2, 0, 0, 1/2).
8. hidden coordinates: (rho, 0) and (0, rho) agree on every product test of the fiducial
   frame and are separated by the first-summand trace.
9. tiles: the Tiles UPB in C^3 (x) C^3 (five orthogonal real product vectors; all 32
   partition rank covers exclude a product vector orthogonal to all five);
   rho = (I - sum P_k)/4 has trace 1, 4 rho^2 = rho, rho = rho^T = Gamma(rho), Gram factor
   2 rho, rank 4, and annihilates each UPB vector. Entanglement then follows from the
   range criterion (a separable state's range is spanned by product vectors in its range),
   which is a declared criterion, not computed.

Refusals: floats and bools in matrix input, a wrong span tuple, a one-entry mutation of
Delta, a non-unitary shift, a forged count, an extendible product set (Tiles without the
stopper, with an explicit orthogonal product vector found), a non-orthogonal Tiles set,
and a negative dimension.

Not computed: real-valued (irrational) versions; quaternionic composite rules; any
classification of operational theories; the general-dimension tensor reconstruction
(TFQ-0410..0416, a Mathlib result in the source).

Usage: python3 scripts/check_local_tomography.py [--json]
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
from math import comb
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location(
    "_cycle_balance_phi1", ROOT / "scripts" / "check_cycle_balance_phi1.py")
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)
rank_exact = _cb.rank_exact
Refusal = _cb.Refusal


def det_exact(M):
    """Determinant of a rational matrix: clear denominators and use the integer
    determinant of check_cycle_balance_phi1 (det(cA) = c^n det(A))."""
    rows = [[Fraction(x) for x in r] for r in M]
    n = len(rows)
    if n == 0:
        return Fraction(1)
    c = 1
    for r in rows:
        for x in r:
            c = c * x.denominator // _gcd(c, x.denominator)
    ints = [[int(x * c) for x in r] for r in rows]
    return Fraction(_cb.det_exact(ints), c ** n)


def _require(cond, detail=None):
    """Explicit check that stays active under python -O (unlike assert)."""
    if not cond:
        raise AssertionError("check failed" if detail is None else repr(detail))


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


# ---------------------------------------------------------------- exact scalars
def _exact(x, name="value"):
    if isinstance(x, bool) or not isinstance(x, (int, Fraction)):
        raise Refusal(f"{name}: exact int or Fraction required, got {type(x).__name__}")
    return Fraction(x)


class G:
    """Gaussian rational re + i im."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re = _exact(re, "re")
        self.im = _exact(im, "im")

    def __add__(self, o):
        o = gq(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return G(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-gq(o))

    def __mul__(self, o):
        o = gq(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return G(self.re, -self.im)

    def norm_sq(self):
        return self.re * self.re + self.im * self.im

    def __eq__(self, o):
        o = gq(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"G({self.re},{self.im})"


def gq(x):
    return x if isinstance(x, G) else G(x)


class H:
    """Rational quaternion w + x i + y j + z k."""
    __slots__ = ("c",)

    def __init__(self, w=0, x=0, y=0, z=0):
        self.c = tuple(_exact(t) for t in (w, x, y, z))

    def __add__(self, o):
        return H(*(a + b for a, b in zip(self.c, o.c)))

    def __mul__(self, o):
        w, x, y, z = self.c
        t, u, v, r = o.c
        return H(w * t - x * u - y * v - z * r, w * u + x * t + y * r - z * v,
                 w * v - x * r + y * t + z * u, w * r + x * v - y * u + z * t)

    def conj(self):
        w, x, y, z = self.c
        return H(w, -x, -y, -z)

    def scale(self, q):
        return H(*(q * a for a in self.c))

    def __eq__(self, o):
        return self.c == o.c

    def coords(self):
        return self.c


def check_matrix(a, name="matrix"):
    if not isinstance(a, list) or not a or any(not isinstance(r, list) for r in a):
        raise Refusal(f"{name}: nonempty list of rows required")
    n = len(a[0])
    if any(len(r) != n for r in a):
        raise Refusal(f"{name}: rectangular matrix required")
    for r in a:
        for x in r:
            if isinstance(x, G):
                continue
            _exact(x, name)
    return a


# ---------------------------------------------------------------- matrices over Q(i)
def gmat(rows):
    check_matrix(rows)
    return [[gq(x) for x in r] for r in rows]


def mmul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), G()) for j in range(len(b[0]))]
            for i in range(len(a))]


def adj(a):
    return [[a[j][i].conj() for j in range(len(a))] for i in range(len(a[0]))]


def kron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def outer(v):
    v = [gq(x) for x in v]
    return [[x * y.conj() for y in v] for x in v]


def scale(c, a):
    return [[gq(c) * x for x in r] for r in a]


def madd(a, b):
    return [[x + y for x, y in zip(r, s)] for r, s in zip(a, b)]


def ident(n):
    return [[G(int(i == j)) for j in range(n)] for i in range(n)]


def trace(a):
    return sum((a[i][i] for i in range(len(a))), G())


def pairing(a, b):
    return trace(mmul(a, b))


def conjugate_by(u, a):
    return mmul(mmul(u, a), adj(u))


def quad(a, v):
    v = [gq(x) for x in v]
    return pairing(a, outer(v))


def herm_coords(a):
    if a != adj(a):
        raise Refusal("Hermitian matrix required")
    d = len(a)
    return ([a[i][i].re for i in range(d)] +
            [p for i in range(d) for j in range(i + 1, d) for p in (a[i][j].re, a[i][j].im)])


def ptA(a, n, m):
    """Partial transpose on the first factor."""
    if len(a) != n * m:
        raise Refusal("bipartite shape mismatch")
    return [[a[(j // m) * m + i % m][(i // m) * m + j % m] for j in range(n * m)]
            for i in range(n * m)]


def controlled_shift(n, m):
    if isinstance(n, bool) or isinstance(m, bool) or not isinstance(n, int) or \
            not isinstance(m, int) or n < 1 or m < 1:
        raise Refusal("positive integer dimensions required")
    return [[G(int(i == (j // m) * m + (j % m + j // m) % m)) for j in range(n * m)]
            for i in range(n * m)]


def verify_unitary(u):
    if mmul(adj(u), u) != ident(len(u)):
        raise Refusal("not unitary")
    return True


# ---------------------------------------------------------------- 1. counts
def K(d, n):
    for v in (d, n):
        if isinstance(v, bool) or not isinstance(v, int) or v < 0:
            raise Refusal("natural numbers required")
    return n + d * comb(n, 2)


def verify_count_claim(d, n, value):
    if K(d, n) != value:
        raise Refusal(f"count claim K_{d}({n}) = {value} is false (it is {K(d, n)})")
    return True


DIM = {"classical": lambda d: d, "real": lambda d: K(1, d), "complex": lambda d: K(2, d),
       "quaternionic": lambda d: K(4, d)}


def case_counts():
    for d in range(8):
        for n in range(1, 7):
            for m in range(1, 7):
                lhs = 4 * (K(d, n * m) - K(d, n) * K(d, m))
                _require(lhs == d * (2 - d) * n * m * (n - 1) * (m - 1))
                if d in (1, 2, 4):
                    _require((lhs == 0) == (d == 2 or n == 1 or m == 1))
    table = {}
    for dl in range(2, 6):
        for parties in (2, 3):
            row = {}
            for name, f in DIM.items():
                prod_ = f(dl) ** parties
                joint = f(dl ** parties)
                row[name] = (prod_, joint)
            holds = [nm for nm, (p, j) in row.items() if p == j]
            _require(holds == ["classical", "complex"], (dl, parties, row))
            table[f"d{dl}_p{parties}"] = row
    expect = {("d2_p2", "complex"): (16, 16), ("d2_p2", "real"): (9, 10),
              ("d2_p2", "quaternionic"): (36, 28), ("d2_p3", "complex"): (64, 64),
              ("d2_p3", "real"): (27, 36), ("d2_p3", "quaternionic"): (216, 120),
              ("d3_p2", "complex"): (81, 81), ("d3_p2", "real"): (36, 45),
              ("d3_p2", "quaternionic"): (225, 153)}
    for (key, name), val in expect.items():
        _require(table[key][name] == val, (key, name, table[key][name]))
    for a in range(2, 6):
        for b in range(2, 6):
            _require(K(1, a * b) - K(1, a) * K(1, b) == comb(a, 2) * comb(b, 2))
            _require(K(4, a) * K(4, b) - K(4, a * b) == 8 * comb(a, 2) * comb(b, 2))
    _require(all(K(1, n) != 9 for n in range(0, 20)) and all(K(4, n) != 36 for n in range(0, 40)))
    _require(K(1, 9) == K(1, 3) ** 2 + comb(3, 2) ** 2 == 45 and K(1, 9) != K(1, 3) ** 2)
    return {"identity_cases": 8 * 36, "legacy_figures": {f"{k[0]}:{k[1]}": v for k, v in expect.items()},
            "real_qutrit_deficit": "K1(9) = 45 = K1(3)^2 + 9"}


# ---------------------------------------------------------------- 2. span census
def units(d):
    if d == 1:
        return [Fraction(1)]
    if d == 2:
        return [G(1), G(0, 1)]
    if d == 4:
        return [H(1), H(0, 1), H(0, 0, 1), H(0, 0, 0, 1)]
    raise Refusal("division algebra dimension must be 1, 2 or 4")


def zero_of(d):
    return {1: Fraction(0), 2: G(), 4: H()}[d]


def one_of(d):
    return {1: Fraction(1), 2: G(1), 4: H(1)}[d]


def conj_s(x):
    return x.conj() if hasattr(x, "conj") else x


def coords_s(x):
    if isinstance(x, G):
        return (x.re, x.im)
    if isinstance(x, H):
        return x.coords()
    return (x,)


def herm_basis(n, d):
    out = []
    for i in range(n):
        a = [[zero_of(d) for _ in range(n)] for _ in range(n)]
        a[i][i] = one_of(d)
        out.append(a)
    for i in range(n):
        for j in range(i + 1, n):
            for u in units(d):
                a = [[zero_of(d) for _ in range(n)] for _ in range(n)]
                a[i][j], a[j][i] = u, conj_s(u)
                out.append(a)
    return out


def skron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def sadj(a):
    return [[conj_s(a[j][i]) for j in range(len(a))] for i in range(len(a))]


def sadd(x, y):
    return x + y


def half(x):
    return x.scale(Fraction(1, 2)) if isinstance(x, H) else (
        G(x.re / 2, x.im / 2) if isinstance(x, G) else x / 2)


def sflat(a):
    return [c for r in a for x in r for c in coords_s(x)]


def span_report(d):
    b = herm_basis(2, d)
    prods = [skron(x, y) for x in b for y in b]
    projected = [[[half(sadd(p, q)) for p, q in zip(r, s)] for r, s in zip(a, sadj(a))]
                 for a in prods]
    return (len(b), len(herm_basis(4, d)), rank_exact([sflat(a) for a in prods]),
            rank_exact([sflat(a) for a in projected]),
            sum(1 for a in prods if sflat(a) != sflat(sadj(a))))


SPAN_EXPECT = {1: (3, 10, 9, 9, 0), 2: (4, 16, 16, 16, 0), 4: (6, 28, 31, 28, 6)}


def verify_span_claim(d, claimed):
    got = span_report(d)
    if tuple(claimed) != got:
        raise Refusal(f"span claim {tuple(claimed)} for d={d} differs from computed {got}")
    return got


def case_spans():
    return {str(d): verify_span_claim(d, t) for d, t in SPAN_EXPECT.items()}


# ---------------------------------------------------------------- 3. real witness
def rmat(rows):
    check_matrix(rows)
    return [[Fraction(x) for x in r] for r in rows]


def rmul(a, b):
    return [[sum((a[i][k] * b[k][j] for k in range(len(b))), Fraction(0)) for j in range(len(b[0]))]
            for i in range(len(a))]


def rkron(a, b):
    return [[x * y for x in ra for y in rb] for ra in a for rb in b]


def rtr(a, b):
    return sum((a[i][j] * b[j][i] for i in range(len(a)) for j in range(len(a))), Fraction(0))


def rident(n):
    return [[Fraction(int(i == j)) for j in range(n)] for i in range(n)]


def principal_minors_nonneg(a):
    n = len(a)
    for mask in range(1, 1 << n):
        ids = [i for i in range(n) if mask >> i & 1]
        if det_exact([[a[i][j] for j in ids] for i in ids]) < 0:
            return False
    return True


Y2 = [[0, -1], [1, 0]]
SYM_BASIS = [[[1, 0], [0, 0]], [[0, 0], [0, 1]], [[0, 1], [1, 0]]]


def verify_real_witness(delta):
    delta = rmat(delta)
    if any(delta[i][j] != delta[j][i] for i in range(4) for j in range(4)):
        raise Refusal("hidden operator not symmetric")
    if rmul(delta, delta) != rident(4):
        raise Refusal("hidden operator does not square to I")
    for a in SYM_BASIS:
        for b in SYM_BASIS:
            if rtr(delta, rkron(rmat(a), rmat(b))) != 0:
                raise Refusal("hidden operator seen by a real product")
    plus = [[(Fraction(int(i == j)) + delta[i][j]) / 4 for j in range(4)] for i in range(4)]
    minus = [[(Fraction(int(i == j)) - delta[i][j]) / 4 for j in range(4)] for i in range(4)]
    for st in (plus, minus):
        if sum(st[i][i] for i in range(4)) != 1 or not principal_minors_nonneg(st):
            raise Refusal("state normalisation or positivity")
        # Gram certificate: rho = 2 rho^T rho (since (I +- Delta)^2 = 2 (I +- Delta))
        if rmul(st, st) != [[x / 2 for x in r] for r in st]:
            raise Refusal("Gram certificate")
    for a in SYM_BASIS:
        for b in SYM_BASIS:
            p = rkron(rmat(a), rmat(b))
            if rtr(plus, p) != rtr(minus, p):
                raise Refusal("local statistics differ")
    return delta, plus, minus


def case_real_witness():
    delta = rkron(rmat(Y2), rmat(Y2))
    _, plus, minus = verify_real_witness(delta)
    _require(plus != minus)
    _require((rtr(plus, delta), rtr(minus, delta)) == (1, -1))
    proj = [[(Fraction(int(i == j)) + delta[i][j]) / 2 for j in range(4)] for i in range(4)]
    _require(rmul(proj, proj) == proj)
    _require((rtr(proj, plus), rtr(proj, minus)) == (1, 0))
    pp = [[Fraction(int(i == j), 4) + delta[i][j] / 8 for j in range(4)] for i in range(4)]
    pm = [[Fraction(int(i == j), 4) - delta[i][j] / 8 for j in range(4)] for i in range(4)]
    _require(principal_minors_nonneg(pp) and principal_minors_nonneg(pm))
    _require((rtr(proj, pp), rtr(proj, pm)) == (Fraction(3, 4), Fraction(1, 4)))
    # orthogonal complement of the nine real products inside Sym_4: coordinates of a
    # symmetric S are its 10 upper entries; the constraints tr(S (a(x)b)) = 0
    idx = [(i, j) for i in range(4) for j in range(i, 4)]
    rows = []
    for a in SYM_BASIS:
        for b in SYM_BASIS:
            p = rkron(rmat(a), rmat(b))
            rows.append([p[j][i] + (p[i][j] if i != j else 0) for (i, j) in idx])
    r = rank_exact(rows)
    _require(r == 9 and len(idx) == 10)
    return {"product_span_rank": r, "sym4_dimension": len(idx), "complement_dimension": 10 - r,
            "rho_on_delta": [1, -1], "projector_values": ["1", "0"], "pfp_pair": ["3/4", "1/4"]}


# ---------------------------------------------------------------- 4/5. fiducials
def fiducials(d):
    if isinstance(d, bool) or not isinstance(d, int) or d < 1:
        raise Refusal("positive integer dimension required")
    out = [outer([int(i == j) for j in range(d)]) for i in range(d)]
    for i in range(d):
        for j in range(i + 1, d):
            for ph in (G(1), G(0, 1)):
                v = [G() for _ in range(d)]
                v[i], v[j] = G(1), ph
                out.append(scale(Fraction(1, 2), outer(v)))
    return out


def case_fiducials():
    res = {}
    for d in (1, 2, 3, 4):
        b = fiducials(d)
        _require(len(b) == d * d)
        _require(all(mmul(p, p) == p and trace(p) == 1 for p in b))
        _require(rank_exact([herm_coords(p) for p in b]) == d * d)
    for n, m in ((1, 3), (2, 2), (2, 3), (3, 2)):
        prods = [kron(a, b) for a in fiducials(n) for b in fiducials(m)]
        r = rank_exact([herm_coords(p) for p in prods])
        _require(r == (n * m) ** 2)
        res[f"{n}x{m}"] = r
    return res


def case_tomographic_basis():
    prods = [kron(a, b) for a in fiducials(2) for b in fiducials(2)]
    coords = [herm_coords(p) for p in prods]
    dc = det_exact(coords)
    gram = [[pairing(p, q).re for q in prods] for p in prods]
    _require(all(pairing(p, q).im == 0 for p in prods for q in prods))
    dg = det_exact(gram)
    _require(dc != 0 and dg != 0)
    return {"functionals": len(prods), "coordinate_det": str(Fraction(dc)),
            "gram_det": str(Fraction(dg))}


# ---------------------------------------------------------------- 6. gates
def calibration_table(transform, n, m):
    prods = [kron(a, b) for a in fiducials(n) for b in fiducials(m)]
    return [[pairing(e, transform(s)) for e in prods] for s in prods]


def case_gates():
    for n, m in ((1, 1), (1, 3), (2, 2), (2, 3), (3, 2), (3, 5)):
        c = controlled_shift(n, m)
        verify_unitary(c)
        for a, b in product(range(n), range(m)):
            inp = outer([int(j == a * m + b) for j in range(n * m)])
            out = outer([int(j == a * m + (a + b) % m) for j in range(n * m)])
            _require(conjugate_by(c, inp) == out)
    for coeff, m in (([G(Fraction(3, 5)), G(0, Fraction(4, 5))], 3),
                     ([G(Fraction(1, 3)), G(Fraction(2, 3)), G(0, Fraction(2, 3))], 5)):
        n = len(coeff)
        _require(sum((z.norm_sq() for z in coeff), Fraction(0)) == 1)
        inp = kron(outer(coeff), outer([1] + [0] * (m - 1)))
        target = [coeff[a] if a == b else G() for a in range(n) for b in range(m)]
        _require(conjugate_by(controlled_shift(n, m), inp) == outer(target))
    bell = scale(Fraction(1, 2), outer([1, 0, 0, 1]))
    w = ptA(bell, 2, 2)
    swap = [[G(int(j == (i % 2) * 2 + i // 2)) for j in range(4)] for i in range(4)]
    _require(w == scale(Fraction(1, 2), swap))
    _require(quad(w, [0, 1, -1, 0]) == -1)
    vecs = [[1, 0], [0, 1], [1, 1], [1, G(0, 1)], [Fraction(3, 5), Fraction(4, 5)]]
    for a, b in product(vecs, repeat=2):
        ov = sum((gq(x).conj() * y for x, y in zip(a, b)), G())
        ab = [gq(x) * y for x in a for y in b]
        _require(quad(w, ab) == G(ov.norm_sq() / 2))
    c = controlled_shift(2, 2)
    seed = kron(scale(Fraction(1, 2), outer([1, 1])), outer([1, 0]))
    _require(conjugate_by(c, seed) == bell)
    _require(quad(conjugate_by(adj(c), w), [0, 1, 0, -1]) == -1)
    ordinary = lambda s: conjugate_by(c, s)
    twisted = lambda s: ptA(conjugate_by(c, ptA(s, 2, 2)), 2, 2)

    def dephased(s):
        a = ordinary(s)
        return [[a[i][j] if i == j else G() for j in range(4)] for i in range(4)]
    for k in range(4):
        cl = outer([int(j == k) for j in range(4)])
        _require(ordinary(cl) == twisted(cl) == dephased(cl))
    _require(calibration_table(ordinary, 2, 2) != calibration_table(twisted, 2, 2))
    _require(calibration_table(ordinary, 2, 2) != calibration_table(dephased, 2, 2))
    pi = scale(Fraction(1, 2), outer([1, G(0, 1)]))
    pp = scale(Fraction(1, 2), outer([1, 1]))
    vals = {"plus_i_ordinary": pairing(kron(pi, pi), ordinary(seed)),
            "plus_i_twisted": pairing(kron(pi, pi), twisted(seed)),
            "plus_ordinary": pairing(kron(pp, pp), ordinary(seed)),
            "plus_dephased": pairing(kron(pp, pp), dephased(seed))}
    _require(vals == {"plus_i_ordinary": G(0), "plus_i_twisted": G(Fraction(1, 2)),
                    "plus_ordinary": G(Fraction(1, 2)), "plus_dephased": G(Fraction(1, 4))})
    _require(ptA(w, 2, 2) == bell)
    return {k: str(v.re) for k, v in vals.items()}


# ---------------------------------------------------------------- 7. witness
def case_witness():
    rho_b = scale(Fraction(1, 2), outer([1, 0, 0, 1]))
    rho_c = madd(scale(Fraction(1, 2), outer([1, 0, 0, 0])), scale(Fraction(1, 2), outer([0, 0, 0, 1])))
    f = madd(scale(Fraction(1, 2), ident(4)), scale(-1, rho_b))
    vb, vc = pairing(f, rho_b), pairing(f, rho_c)
    _require(vb == G(Fraction(-1, 2)) and vc == G(0))
    _require([rho_b[i][i] for i in range(4)] == [rho_c[i][i] for i in range(4)])
    # F is the partial transpose of the singlet projector
    singlet = scale(Fraction(1, 2), outer([0, 1, -1, 0]))
    _require(ptA(singlet, 2, 2) == f)
    return {"F_on_bell": str(vb.re), "F_on_mixture": str(vc.re), "source_display_on_mixture": "1/4 (arithmetic slip at qm_071:225; the source note gives 0)",
            "shared_table": [str(rho_b[i][i].re) for i in range(4)]}


# ---------------------------------------------------------------- 8. hidden coordinates
def doubled_prepare(a, b):
    """Doubled carrier Herm(4) x Herm(4): pi(A, B) = (A (x) B / 2, A (x) B / 2)."""
    half_ab = scale(Fraction(1, 2), kron(a, b))
    return (half_ab, half_ab)


def doubled_product_test(e, f, state):
    """tau(E, F)(X1, X2) = tr((E (x) F)(X1 + X2)): the product tests see only X1 + X2."""
    return pairing(kron(e, f), madd(state[0], state[1]))


def doubled_first_summand(state):
    """A joint test outside the product tests: the trace of the first summand."""
    return trace(state[0])


def case_hidden():
    loc = fiducials(2)
    zero = [[G() for _ in range(4)] for _ in range(4)]
    # product preparations give product statistics on the doubled carrier
    for a in loc:
        for b in loc:
            st = doubled_prepare(a, b)
            for e in loc:
                for f in loc:
                    _require(doubled_product_test(e, f, st) == pairing(e, a) * pairing(f, b))
    # (rho, 0) and (0, rho) are distinct states with identical product statistics ...
    states = [kron(a, b) for a in loc for b in loc]
    for rho in states:
        first, second = (rho, zero), (zero, rho)
        _require(first != second)
        _require(all(doubled_product_test(e, f, first) == doubled_product_test(e, f, second)
                   for e in loc for f in loc))
        # ... and the first-summand trace separates them
        _require(doubled_first_summand(first) != doubled_first_summand(second))
    # control: on the ordinary carrier the same product tests do separate distinct states
    coords = [herm_coords(kron(e, f)) for e in loc for f in loc]
    _require(rank_exact(coords) == 16)
    rho0, rho1 = states[0], states[5]
    _require(rho0 != rho1)
    _require(any(pairing(kron(e, f), rho0) != pairing(kron(e, f), rho1) for e in loc for f in loc))
    return {"product_tests": len(loc) ** 2, "hidden_pairs": len(states),
            "ordinary_product_test_rank": 16, "first_summand_traces": ["1", "0"]}


# ---------------------------------------------------------------- 9. tiles
TILES = (((1, 0, 0), (1, -1, 0)), ((1, -1, 0), (0, 0, 1)), ((0, 0, 1), (0, 1, -1)),
         ((0, 1, -1), (1, 0, 0)), ((1, 1, 1), (1, 1, 1)))


def _rank3(rows):
    return bool(rows) and rank_exact([list(r) for r in rows]) == 3


def verify_upb(factors):
    for a, b in factors:
        if len(a) != 3 or len(b) != 3:
            raise Refusal("three-coordinate factors required")
        for x in (*a, *b):
            _exact(x, "factor")
    vecs = [[Fraction(x) * y for x in a for y in b] for a, b in factors]
    for i, j in combinations(range(len(vecs)), 2):
        if sum(x * y for x, y in zip(vecs[i], vecs[j])) != 0:
            raise Refusal(f"product vectors {i} and {j} are not orthogonal")
    k = len(factors)
    for mask in range(1 << k):
        side_a = [factors[t][0] for t in range(k) if mask >> t & 1]
        side_b = [factors[t][1] for t in range(k) if not mask >> t & 1]
        if not (_rank3(side_a) or _rank3(side_b)):
            # an orthogonal product vector exists: a ⟂ side_a, b ⟂ side_b
            a = _null_vector(side_a)
            b = _null_vector(side_b)
            raise Refusal(f"extendible: product vector {a} (x) {b} is orthogonal to all")
    return vecs, 1 << k


def _null_vector(rows):
    for cand in product(range(-2, 3), repeat=3):
        if any(cand) and all(sum(Fraction(x) * y for x, y in zip(r, cand)) == 0 for r in rows):
            return list(cand)
    raise Refusal("no small null vector")


def case_tiles():
    vecs, covers = verify_upb(TILES)
    norms = [sum(x * x for x in v) for v in vecs]
    rho = [[(Fraction(int(i == j)) - sum(v[i] * v[j] / n for v, n in zip(vecs, norms))) / 4
            for j in range(9)] for i in range(9)]
    _require(sum(rho[i][i] for i in range(9)) == 1)
    _require([[4 * x for x in r] for r in rmul(rho, rho)] == rho)
    _require(all(rho[i][j] == rho[j][i] for i in range(9) for j in range(9)))
    pt = [[rho[3 * (j // 3) + i % 3][3 * (i // 3) + j % 3] for j in range(9)] for i in range(9)]
    _require(pt == rho)
    g = [[2 * x for x in r] for r in rho]
    _require(rmul([list(c) for c in zip(*g)], g) == rho)
    _require(rank_exact(rho) == 4)
    for v in vecs:
        _require(all(sum(rho[i][j] * v[j] for j in range(9)) == 0 for i in range(9)))
    return {"partition_covers": covers, "trace": "1", "rank": 4, "ppt": True,
            "criterion": "range criterion (cited, not checked): the product vectors of a separable decomposition lie in range(rho) = UPB-perp, and no product vector is orthogonal to the UPB"}


# ---------------------------------------------------------------- driver
def _valid_cases():
    return [("valid:counts", case_counts), ("valid:spans", case_spans),
            ("valid:real_witness", case_real_witness), ("valid:fiducials", case_fiducials),
            ("valid:tomographic_basis", case_tomographic_basis), ("valid:gates", case_gates),
            ("valid:witness", case_witness), ("valid:hidden_coordinates", case_hidden),
            ("valid:tiles", case_tiles)]


def _refusal_cases():
    def float_entry():
        gmat([[0.5, 0], [0, 1]])

    def bool_entry():
        rmat([[True, 0], [0, 1]])

    def wrong_span():
        verify_span_claim(4, (6, 28, 31, 31, 6))

    def mutated_delta():
        d = rkron(rmat(Y2), rmat(Y2))
        d[0][0] += 1
        verify_real_witness(d)

    def nonunitary_shift():
        c = controlled_shift(2, 2)
        c[0][1] = G(1)
        verify_unitary(c)

    def forged_count():
        verify_count_claim(1, 4, 9)

    def extendible():
        verify_upb(TILES[:4])

    def nonorthogonal():
        verify_upb(TILES[:4] + (((1, 1, 0), (1, 1, 1)),))

    def negative_dimension():
        K(1, -2)

    return [("refusal:float_entry", float_entry), ("refusal:bool_entry", bool_entry),
            ("refusal:wrong_span_tuple", wrong_span), ("refusal:mutated_delta", mutated_delta),
            ("refusal:nonunitary_shift", nonunitary_shift), ("refusal:forged_count", forged_count),
            ("refusal:extendible_product_set", extendible),
            ("refusal:nonorthogonal_tiles", nonorthogonal),
            ("refusal:negative_dimension", negative_dimension)]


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
        print(json.dumps({"label": "FINITE_COMPUTATION", "ok": good, "cases": res}, indent=1,
                         default=str))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: "
              f"{'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
