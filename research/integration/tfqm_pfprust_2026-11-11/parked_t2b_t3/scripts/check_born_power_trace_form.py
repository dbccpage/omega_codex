#!/usr/bin/env python3
"""Exact checks for the Born power rule, the effect-additive trace form in every
dimension tried, its Gaussian-rational twin, and the readout cone on Z[zeta_12].
Every figure is FINITE_COMPUTATION over exact Fractions (no floats are accepted).

Sources (read-only references; the statements are reconstructed, no legacy code or data
file is loaded):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/python/src/qm/born_effect_valuation.py
  and code/rust/src/qm/born_effect_valuation.rs (midpoint extension, representing matrix,
  three controls); code/python/src/qm/born_hermitian_valuation.py and
  code/rust/src/qm/born_hermitian_valuation.rs (the Gaussian-rational twin and its
  imaginary-leak control); dag/derivations/10_finite_qm_core/sources/
  foundational_derivation_closure_finite_map.md part (c) and
  finite_quantum_mechanics_proofs.md section 2.1 (the Z[zeta_12] readouts);
  code/python/src/qm/structure_exact.py (the power table).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/tests/core_quantum_physics/synthesis/born_power_rule_pairing.rs (the d = 2
  first-power fit) and code/rust/core_quantum_physics/src/quantum_import_finite_maps/
  foundational_derivation_closure.rs (the QM-219 Z12 part).

What is checked.
1. Trace form, rational symmetric n x n (n = 2, 3). A valuation v on effects
   0 <= E <= I is extended by L(A) = 2t v((A + tI)/(2t)) - t, and rho is read off the
   symmetric matrix units: rho_ii = L(E_ii), rho_ij = L(E_ij + E_ji)/2. For a Born
   valuation E -> tr(rho0 E) the extension is the same at several bounds t, rho0 is
   recovered, rho0 is certified PSD by an exact LDL^T decomposition (or refuted by an
   exact vector with negative value), has trace 1, and agrees with v on a list of
   effects. Three controls each fail one axiom: E -> E00^2 (not additive; the extension
   depends on the bound), E -> 2 E00 - E22 at n = 3 (additive and unital, not positive;
   rho = diag(2, 0, -1) with witness (0, 0, 1) of value -1), and E -> 2 tr(rho0 E) (not
   unital; the extension is 2 tr(rho0 A) + t).
   The general-n theorem is NOT derived here: these are checks on finite instances. The
   Lean module carries n = 2 (WitnessedDifference.BornPowerTraceForm.Effect2).
2. Trace form, Gaussian-rational Hermitian 2 x 2. v(E) = re tr(rho0 E) is recovered as
   rho_ji = L(E_ij) - i L(i E_ij), extending through the Hermitian part. Control: the
   imaginary leak v(E) = re E00 + im E01 is unital and real-linear and equals
   re tr(R E) for the non-Hermitian R = [[1, 0], [-i, 0]]; the matrix read off along
   Hermitian parts is the Hermitian part of R, [[1, i/2], [-i/2, 0]], which has the
   negative witness (-i/2, 1) of value -1/4, and the rank-one effect of that witness
   gets v = -1/5.
3. Z[zeta_12] with zeta^4 = zeta^2 - 1 on the basis 1, zeta, zeta^2, zeta^3. The map
   S -> M^T S M - S on symmetric 4 x 4 matrices (M = multiplication by zeta) has rank 8
   of 10; its kernel is spanned by the Gram matrices of N0 and N1, where
   x xbar = N0(x) + N1(x) sqrt3. The only zeta-invariant linear form is 0 (rank of
   M^T - I is 4), and (zeta - 1)(-zeta^2 - zeta^3) = 1. Units v+- = 2 +- sqrt3 have
   (N0, N1) = (7, +-4), their squares (97, +-56); R_{1,1}(v+) = 11, R_{1,1}(v-) = 3. The
   Galois automorphism zeta -> zeta^5 fixes N0 and negates N1 (as Gram matrices). The
   leading minors of the Gram matrix of R_{A,B} = A N0 + B N1 are A, (4A^2 - B^2)/4,
   A(3A^2 - B^2)/4, (3A^2 - B^2)^2/16: checked as polynomial identities (degree at most
   4 in each of A, B, compared on a 5 x 5 grid, which determines such polynomials), so
   R_{A,B} is positive definite exactly when A > 0 and B^2 < 3A^2 (Sylvester). Positivity
   on the lattice points is not computed separately.
4. Power table p = 1..16 (exact): the frame sum 1 + (3/5)^p + (4/5)^p equals 2 only at
   p = 2; the shared ray of psi = (1, 1, 0) gets weight 1/2 in both contexts only at
   p = 2; I3(|t|^p) at (1, 1, 1) vanishes at p = 1 and p = 2 (so the unit triple alone
   does not select p = 2) and at (1, 1, -1) only at p = 2. The d = 2 first-power fit on
   e1, e2, r = (3, 4)/5 is [[1, 1/14], [1/14, 0]] (determinant -1/196) and gives
   s = (4, 3)/5 the value 124/175, not 4/7; the four linear equations have no common
   solution (checked by exact elimination).

Not checked: any real-valued or continuity statement; Gleason; the trace form for n > 3.

Usage: python3 scripts/check_born_power_trace_form.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial
control is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]

_spec = importlib.util.spec_from_file_location(
    "cycle_balance_phi1_for_born", ROOT / "scripts/check_cycle_balance_phi1.py")
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)
rank_exact = _cb.rank_exact
solve_exact = _cb.solve_exact

F = Fraction


class Refusal(Exception):
    """An input or a certificate was rejected."""


# ---------------------------------------------------------------- exact admission
def _q(x):
    if type(x) is int or type(x) is Fraction:
        return F(x)
    raise Refusal(f"entry {x!r} is not an exact int or Fraction")


def matrix(rows):
    if not isinstance(rows, (list, tuple)) or not rows:
        raise Refusal("nonempty square matrix required")
    n = len(rows)
    m = []
    for r in rows:
        if not isinstance(r, (list, tuple)) or len(r) != n:
            raise Refusal("nonempty square matrix required")
        m.append([_q(x) for x in r])
    return m


def identity(n):
    return [[F(int(i == j)) for j in range(n)] for i in range(n)]


def madd(A, B):
    return [[a + b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def msub(A, B):
    return [[a - b for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mscale(c, A):
    return [[c * a for a in r] for r in A]


def transpose(A):
    return [list(r) for r in zip(*A)]


def trace_mul(A, B):
    n = len(A)
    return sum(A[i][j] * B[j][i] for i in range(n) for j in range(n))


def qform(A, x):
    n = len(A)
    return sum(x[i] * A[i][j] * x[j] for i in range(n) for j in range(n))


def unit_sym(n, i, j):
    """The symmetric matrix unit E_ij + E_ji (E_ii on the diagonal)."""
    M = [[F(0)] * n for _ in range(n)]
    M[i][j] = F(1)
    M[j][i] = F(1)
    return M


# ---------------------------------------------------------------- rational PSD by LDL^T
def psd_certificate(E):
    """Exact certificate: the decomposition is re-multiplied, the witness re-evaluated."""
    E = matrix(E)
    if E != transpose(E):
        raise Refusal("symmetric matrix required")
    n = len(E)
    M = [r[:] for r in E]
    terms = []
    for p in range(n):
        piv = M[p][p]
        if piv < 0 or (piv == 0 and any(M[j][p] != 0 for j in range(p + 1, n))):
            y = [F(int(i == p)) for i in range(n)]
            if piv == 0:
                j = next(j for j in range(p + 1, n) if M[j][p] != 0)
                c, m = M[j][p], M[j][j]
                y[j] = -c * (F(1) if m <= 0 else 1 / m)
            x = y[:]
            for k, d, w in reversed(terms):
                x[k] = -sum(w[i] * x[i] for i in range(k + 1, n))
            val = qform(E, x)
            if not val < 0:
                raise Refusal("internal: witness is not negative")
            return {"psd": False, "witness": x, "value": val}
        if piv == 0:
            continue
        w = [M[p][i] / piv for i in range(n)]
        terms.append((p, piv, w))
        M = [[M[i][j] - piv * w[i] * w[j] for j in range(n)] for i in range(n)]
    S = [[sum(d * w[i] * w[j] for _, d, w in terms) for j in range(n)] for i in range(n)]
    if S != E or any(d < 0 for _, d, _ in terms):
        raise Refusal("internal: decomposition does not reconstruct")
    return {"psd": True, "terms": [(d, w) for _, d, w in terms]}


def is_psd(E):
    return psd_certificate(E)["psd"]


def is_effect(E):
    E = matrix(E)
    return is_psd(E) and is_psd(msub(identity(len(E)), E))


def rank_one_effect(x):
    x = [_q(a) for a in x]
    nrm = sum(a * a for a in x)
    if nrm == 0:
        raise Refusal("nonzero vector required")
    return [[a * b / nrm for b in x] for a in x]


# ---------------------------------------------------------------- rational trace form
def order_bound(A):
    return sum(abs(a) for r in A for a in r) + 1


def extend(v, A, t=None):
    """L(A) = 2t v((A + tI)/(2t)) - t on a symmetric A."""
    A = matrix(A)
    if A != transpose(A):
        raise Refusal("symmetric matrix required")
    t = order_bound(A) if t is None else _q(t)
    if t <= 0:
        raise Refusal("positive bound required")
    mid = mscale(1 / (2 * t), madd(A, mscale(t, identity(len(A)))))
    if not is_effect(mid):
        raise Refusal("bound too small: the midpoint is not an effect")
    return 2 * t * _q(v(mid)) - t


def representing_matrix(v, n):
    rho = [[F(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(i, n):
            val = extend(v, unit_sym(n, i, j))
            if i == j:
                rho[i][i] = val
            else:
                rho[i][j] = rho[j][i] = val / 2
    return rho


def born_certificate(v, n, effects, bounds=(F(5), F(7, 2), F(9))):
    effects = [matrix(E) for E in effects]
    if any(len(E) != n or E != transpose(E) or not is_effect(E) for E in effects):
        raise Refusal("symmetric effects of dimension n required")
    rho = representing_matrix(v, n)
    cert = psd_certificate(rho)
    consistent = all(len({extend(v, A, t) for t in bounds}) == 1
                     for A in [identity(n)] + [unit_sym(n, i, j)
                                               for i in range(n) for j in range(i, n)])
    return {
        "rho": rho,
        "trace": sum(rho[i][i] for i in range(n)),
        "psd": cert["psd"],
        "certificate": cert,
        "agrees": all(trace_mul(rho, E) == _q(v(E)) for E in effects),
        "consistent": consistent,
    }


def additive_on(v, pairs):
    for E, Fm in pairs:
        if not (is_effect(E) and is_effect(Fm) and is_effect(madd(E, Fm))):
            raise Refusal("effect pair with an effect sum required")
    return all(_q(v(madd(E, Fm))) == _q(v(E)) + _q(v(Fm)) for E, Fm in pairs)


def born_valuation(rho):
    rho = matrix(rho)
    return lambda E: trace_mul(rho, E)


RHO2 = [[F(2, 3), F(1, 5)], [F(1, 5), F(1, 3)]]
RHO3 = [[F(1, 2), F(1, 8), F(0)], [F(1, 8), F(1, 4), F(-1, 10)], [F(0), F(-1, 10), F(1, 4)]]


def effects_of(n):
    out = [identity(n), mscale(F(1, 2), identity(n))]
    rays = {2: [(1, 0), (0, 1), (3, 4), (4, -3), (1, 1), (2, -1)],
            3: [(1, 0, 0), (0, 1, 0), (1, 2, 2), (2, -2, 1), (3, 4, 0), (0, 3, 4)]}[n]
    out += [rank_one_effect(x) for x in rays]
    out.append(mscale(F(1, 3), madd(rank_one_effect(rays[2]), rank_one_effect(rays[3]))))
    return out


def pairs_of(n):
    rays = {2: [((3, 4), (4, -3)), ((1, 1), (1, -1))],
            3: [((1, 2, 2), (2, -2, 1)), ((3, 4, 0), (0, 0, 1))]}[n]
    out = [(mscale(F(1, 2), identity(n)), mscale(F(1, 2), identity(n)))]
    out += [(rank_one_effect(x), rank_one_effect(y)) for x, y in rays]
    return out


def square_valuation(E):
    return E[0][0] * E[0][0]


def bad_linear_valuation(E):
    if len(E) != 3:
        raise Refusal("three-dimensional control")
    return 2 * E[0][0] - E[2][2]


# ---------------------------------------------------------------- Gaussian rationals
class G:
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = _q(re), _q(im)

    def __add__(self, o):
        o = _g(o)
        return G(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __sub__(self, o):
        o = _g(o)
        return G(self.re - o.re, self.im - o.im)

    def __rsub__(self, o):
        return _g(o) - self

    def __mul__(self, o):
        o = _g(o)
        return G(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def __neg__(self):
        return G(-self.re, -self.im)

    def conj(self):
        return G(self.re, -self.im)

    def __eq__(self, o):
        o = _g(o)
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"({self.re}+{self.im}i)"


def _g(x):
    if isinstance(x, G):
        return x
    return G(_q(x), 0)


I = G(0, 1)


def gmatrix(rows):
    if not isinstance(rows, (list, tuple)) or not rows:
        raise Refusal("nonempty square matrix required")
    n = len(rows)
    out = []
    for r in rows:
        if not isinstance(r, (list, tuple)) or len(r) != n:
            raise Refusal("nonempty square matrix required")
        out.append([_g(x) for x in r])
    return out


def adjoint(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A))]


def herm_part(A):
    return [[(a + b) * F(1, 2) for a, b in zip(ra, rb)] for ra, rb in zip(A, adjoint(A))]


def gtrace_mul(A, B):
    n = len(A)
    s = G(0)
    for i in range(n):
        for j in range(n):
            s = s + A[i][j] * B[j][i]
    return s


def hform(A, x):
    n = len(A)
    s = G(0)
    for i in range(n):
        for j in range(n):
            s = s + x[i].conj() * A[i][j] * x[j]
    return s


def herm_psd_certificate(E):
    """LDL* for a Hermitian matrix: ('psd') or a vector x with x* E x < 0."""
    E = gmatrix(E)
    if E != adjoint(E):
        raise Refusal("Hermitian matrix required")
    n = len(E)
    M = [r[:] for r in E]
    terms = []
    for p in range(n):
        piv = M[p][p].re
        if piv < 0 or (piv == 0 and any(M[j][p] != G(0) for j in range(p + 1, n))):
            y = [G(int(i == p)) for i in range(n)]
            if piv == 0:
                j = next(j for j in range(p + 1, n) if M[j][p] != G(0))
                c, m = M[j][p], M[j][j].re
                y[j] = -c * (F(1) if m <= 0 else 1 / m)
            x = y[:]
            for k, d, w in reversed(terms):
                s = G(0)
                for i in range(k + 1, n):
                    s = s + w[i].conj() * x[i]
                x[k] = -s
            val = hform(E, x)
            if not (val.im == 0 and val.re < 0):
                raise Refusal("internal: witness is not negative")
            return {"psd": False, "witness": x, "value": val.re}
        if piv == 0:
            continue
        w = [M[i][p] * (1 / piv) for i in range(n)]
        terms.append((p, piv, w))
        M = [[M[i][j] - w[i] * w[j].conj() * piv for j in range(n)] for i in range(n)]
    S = [[sum((w[i] * w[j].conj() * d for _, d, w in terms), G(0)) for j in range(n)]
         for i in range(n)]
    if S != E:
        raise Refusal("internal: decomposition does not reconstruct")
    return {"psd": True}


def herm_is_effect(E):
    E = gmatrix(E)
    if E != adjoint(E):
        return False
    n = len(E)
    Id = [[G(int(i == j)) for j in range(n)] for i in range(n)]
    return (herm_psd_certificate(E)["psd"] and
            herm_psd_certificate([[a - b for a, b in zip(ra, rb)] for ra, rb in zip(Id, E)])["psd"])


def herm_extend(v, A, t=F(5)):
    """L(A) = 2t v((H(A) + tI)/(2t)) - t, with H(A) the Hermitian part."""
    A = herm_part(gmatrix(A))
    n = len(A)
    mid = [[(A[i][j] + (t if i == j else 0)) * (1 / (2 * t)) for j in range(n)] for i in range(n)]
    if not herm_is_effect(mid):
        raise Refusal("bound too small: the midpoint is not an effect")
    return 2 * t * _q(v(mid)) - t


def herm_representing_matrix(v, n, t=F(5)):
    rho = [[G(0)] * n for _ in range(n)]
    for i in range(n):
        for j in range(n):
            one = [[G(int(r == i and c == j)) for c in range(n)] for r in range(n)]
            ii = [[I if (r == i and c == j) else G(0) for c in range(n)] for r in range(n)]
            rho[j][i] = G(herm_extend(v, one, t), -herm_extend(v, ii, t))
    return rho


def herm_rank_one(x):
    x = [_g(a) for a in x]
    nrm = sum((a.conj() * a).re for a in x)
    if nrm == 0:
        raise Refusal("nonzero vector required")
    return [[a * b.conj() * (1 / nrm) for b in x] for a in x]


GRHO2 = [[G(F(1, 2)), G(F(1, 4), F(-1, 4))], [G(F(1, 4), F(1, 4)), G(F(1, 2))]]


def imaginary_leak(E):
    return E[0][0].re + E[0][1].im


# ---------------------------------------------------------------- Z[zeta_12]
def z12_mul(x, y):
    p = [0] * 7
    for i in range(4):
        for j in range(4):
            p[i + j] += x[i] * y[j]
    # zeta^4 = zeta^2 - 1, zeta^5 = zeta^3 - zeta, zeta^6 = -1
    return (p[0] - p[4] - p[6], p[1] - p[5], p[2] + p[4], p[3] + p[5])


def z12_bar(x):
    return (x[0] + x[2], x[1], -x[2], -x[1] - x[3])


def z12_sigma(x):
    return (x[0] + x[2], -x[1], -x[2], x[1] + x[3])


def norms(x):
    y = z12_mul(x, z12_bar(x))
    if y[2] != 0 or y[1] != -2 * y[3]:
        raise Refusal("internal: x xbar is not in Z[sqrt3]")
    return y[0], -y[3]


def gram_of(form):
    """Gram matrix of an integer quadratic form on Z^4 by polarisation."""
    e = [tuple(int(i == k) for i in range(4)) for k in range(4)]
    G_ = [[F(0)] * 4 for _ in range(4)]
    for i in range(4):
        for j in range(4):
            s = tuple(a + b for a, b in zip(e[i], e[j]))
            G_[i][j] = F(form(s) - form(e[i]) - form(e[j]), 2) if i != j else F(form(e[i]))
    return G_


def mat_of(f):
    """Matrix (columns = images of the basis) of a Z-linear map on Z^4."""
    cols = [f(tuple(int(i == k) for i in range(4))) for k in range(4)]
    return [[F(cols[k][i]) for k in range(4)] for i in range(4)]


def mmul(A, B):
    return [[sum(A[i][k] * B[k][j] for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


SYM_BASIS = [(i, j) for i in range(4) for j in range(i, 4)]


def sym_from_vec(c):
    S = [[F(0)] * 4 for _ in range(4)]
    for (i, j), a in zip(SYM_BASIS, c):
        S[i][j] = S[j][i] = a
    return S


def invariance_operator(M):
    """The 10 x 10 matrix of S -> M^T S M - S on symmetric 4 x 4 matrices."""
    cols = []
    for k in range(10):
        S = sym_from_vec([F(int(t == k)) for t in range(10)])
        T = msub(mmul(mmul(transpose(M), S), M), S)
        cols.append([T[i][j] for i, j in SYM_BASIS])
    return [[cols[k][r] for k in range(10)] for r in range(10)]


def det_q(M):
    """Determinant by Fraction elimination (rational entries; det_exact in
    check_cycle_balance_phi1 is integer-only)."""
    A = [[F(x) for x in r] for r in M]
    n, d = len(A), F(1)
    for c in range(n):
        p = next((r for r in range(c, n) if A[r][c] != 0), None)
        if p is None:
            return F(0)
        if p != c:
            A[c], A[p] = A[p], A[c]
            d = -d
        d *= A[c][c]
        for r in range(c + 1, n):
            f = A[r][c] / A[c][c]
            A[r] = [a - f * b for a, b in zip(A[r], A[c])]
    return d


def leading_minors(S):
    return [det_q([r[:k] for r in S[:k]]) for k in range(1, len(S) + 1)]


def zeta12_report():
    zeta = (0, 1, 0, 0)
    M = mat_of(lambda x: z12_mul(zeta, x))
    op = invariance_operator(M)
    G0 = gram_of(lambda x: norms(x)[0])
    G1 = gram_of(lambda x: norms(x)[1])
    vec = lambda S: [S[i][j] for i, j in SYM_BASIS]
    kernel_rank = rank_exact([vec(G0), vec(G1)])
    in_kernel = all(all(sum(r[k] * c for k, c in enumerate(vec(S))) == 0 for r in op)
                    for S in (G0, G1))
    lin_rank = rank_exact(msub(transpose(M), identity(4)))
    Sg = mat_of(z12_sigma)
    galois = (mmul(mmul(transpose(Sg), G0), Sg) == G0 and
              mmul(mmul(transpose(Sg), G1), Sg) == mscale(F(-1), G1))
    vplus, vminus = (2, 2, 0, -1), (2, -2, 0, 1)
    R = lambda A, B, x: A * norms(x)[0] + B * norms(x)[1]
    grid = [F(k) for k in (-2, -1, 1, 2, 3)]
    minors_ok = True
    pd_agree = True
    for A in grid:
        for B in grid:
            S = madd(mscale(A, G0), mscale(B, G1))
            got = leading_minors(S)
            want = [A, (4 * A * A - B * B) / 4, A * (3 * A * A - B * B) / 4,
                    (3 * A * A - B * B) ** 2 / 16]
            minors_ok &= got == want
            pd = all(m > 0 for m in got)
            pd_agree &= pd == (A > 0 and B * B < 3 * A * A)
    return {
        "operator_rank": rank_exact(op),
        "kernel_spanned_by_N0_N1": in_kernel and kernel_rank == 2 and rank_exact(op) == 8,
        "linear_invariants_rank": lin_rank,
        "unit_relation": z12_mul((-1, 1, 0, 0), (0, 0, -1, -1)) == (1, 0, 0, 0),
        "norms_vplus": norms(vplus), "norms_vminus": norms(vminus),
        "norms_vplus_sq": norms(z12_mul(vplus, vplus)),
        "norms_vminus_sq": norms(z12_mul(vminus, vminus)),
        "R11": (R(1, 1, vplus), R(1, 1, vminus)),
        "sigma_vplus_is_vminus": z12_sigma(vplus) == vminus,
        "galois_fixes_N0_negates_N1": galois,
        "phase_blind": mmul(mmul(transpose(M), G0), M) == G0 and
        mmul(mmul(transpose(M), G1), M) == G1,
        "minor_formulas": minors_ok,
        "positive_definite_iff": pd_agree,
        "minors_R11": leading_minors(madd(G0, G1)),
    }


# ---------------------------------------------------------------- power table
def power_table(pmax=16):
    rows = []
    for p in range(1, pmax + 1):
        frame = 1 + F(3, 5) ** p + F(4, 5) ** p
        w_std = F(1, 2)
        w_rot = 1 / frame
        i3 = lambda a, b, c: sum(s * abs(t) ** p for s, t in [
            (1, a + b + c), (-1, a + b), (-1, a + c), (-1, b + c), (1, a), (1, b), (1, c)])
        rows.append({"p": p, "frame_additive": F(3, 5) ** p + F(4, 5) ** p == 1,
                     "context_free": w_std == w_rot,
                     "i3_111": i3(1, 1, 1), "i3_11m1": i3(1, 1, -1)})
    return rows


def power_rule(c, psi, p):
    if type(p) is not int or p < 1:
        raise Refusal("integer power p >= 1 required")
    c = [[_q(a) for a in b] for b in c]
    d = len(c)
    if any(len(b) != d for b in c) or len(psi) != d:
        raise Refusal("a context of d vectors in dimension d required")
    for i in range(d):
        for j in range(d):
            if sum(a * b for a, b in zip(c[i], c[j])) != int(i == j):
                raise Refusal("context is not orthonormal")
    ov = [abs(sum(a * _q(b) for a, b in zip(v, psi))) ** p for v in c]
    tot = sum(ov)
    if tot == 0:
        raise Refusal("zero state")
    return [o / tot for o in ov]


def first_power_fit():
    e1, e2 = (F(1), F(0)), (F(0), F(1))
    r, s = (F(3, 5), F(4, 5)), (F(4, 5), F(3, 5))
    ctx = {"e": [e1, e2], "r": [r, (F(-4, 5), F(3, 5))], "s": [s, (F(-3, 5), F(4, 5))]}
    w = {k: power_rule(v, e1, 1)[0] for k, v in ctx.items()}
    f01 = (w["r"] - r[0] ** 2 * w["e"]) / (2 * r[0] * r[1])
    fit = [[w["e"], f01], [f01, F(0)]]
    rows = [[x * x, 2 * x * y, y * y] for x, y in (e1, e2, r, s)]
    rhs = [w["e"], 1 - w["e"], w["r"], w["s"]]
    return {"weights": w, "fit": fit, "det": fit[0][0] * fit[1][1] - fit[0][1] ** 2,
            "fit_on_s": qform(fit, list(s)), "system": solve_exact(rows, rhs)}


# ---------------------------------------------------------------- cases
def _expect(cond, msg):
    if not cond:
        raise AssertionError(msg)


def _valid_cases():
    def born(n, rho):
        v = born_valuation(rho)
        c = born_certificate(v, n, effects_of(n))
        _expect(c["rho"] == matrix(rho), "rho not recovered")
        _expect(c["psd"] and c["agrees"] and c["consistent"] and c["trace"] == 1, str(c))
        _expect(additive_on(v, pairs_of(n)), "Born valuation not additive")
        return f"n={n}: rho recovered, PSD, trace 1, agrees on {len(effects_of(n))} effects"

    def square():
        _expect(not additive_on(square_valuation, pairs_of(2)), "square valuation additive")
        vals = [extend(square_valuation, identity(2), t) for t in (F(1), F(2))]
        _expect(vals == [F(1), F(1, 4)], f"extension values {vals}")
        return "E00^2: not additive; L(I) = 1 at t = 1 and 1/4 at t = 2"

    def bad_linear():
        c = born_certificate(bad_linear_valuation, 3, [])
        _expect(c["rho"] == [[2, 0, 0], [0, 0, 0], [0, 0, -1]] and c["trace"] == 1, str(c))
        _expect(not c["psd"] and c["certificate"]["witness"] == [0, 0, 1]
                and c["certificate"]["value"] == -1, str(c["certificate"]))
        _expect(additive_on(bad_linear_valuation, pairs_of(3)), "linear control not additive")
        return "2 E00 - E22: rho = diag(2, 0, -1), witness (0, 0, 1), value -1"

    def unit_drop():
        v = lambda E: 2 * trace_mul(matrix(RHO2), E)
        vals = [extend(v, identity(2), t) for t in (F(5), F(9))]
        _expect(v(identity(2)) == 2 and vals == [F(7), F(11)], f"{vals}")
        return "2 tr(rho E): v(I) = 2, L(I) = 2 + t depends on the bound"

    def hermitian():
        v = lambda E: gtrace_mul(gmatrix(GRHO2), E).re
        rho = herm_representing_matrix(v, 2)
        _expect(rho == gmatrix(GRHO2), f"{rho}")
        _expect(herm_psd_certificate(rho)["psd"], "not PSD")
        effs = [herm_rank_one(x) for x in ([1, 0], [G(1), I], [G(3), G(0, 4)], [G(1, 1), G(2)])]
        _expect(all(herm_is_effect(E) for E in effs), "fixture effects")
        _expect(all(gtrace_mul(rho, E).re == v(E) for E in effs), "disagrees")
        return "Q(i): rho recovered along 1 and i, PSD, agrees on 4 rank-one effects"

    def leak():
        R = gmatrix([[G(1), G(0)], [G(0, -1), G(0)]])
        _expect(R != adjoint(R), "leak matrix is Hermitian")
        effs = [herm_rank_one(x) for x in ([1, 0], [G(1), I], [G(3), G(0, 4)], [G(1, 1), G(2)])]
        _expect(all(gtrace_mul(R, E).re == imaginary_leak(E) for E in effs), "R does not represent")
        H = herm_representing_matrix(imaginary_leak, 2)
        _expect(H == herm_part(R) and H == adjoint(H), f"{H}")
        _expect(H == gmatrix([[G(1), G(0, F(1, 2))], [G(0, F(-1, 2)), G(0)]]), f"{H}")
        c = herm_psd_certificate(H)
        _expect(not c["psd"] and c["witness"] == [G(0, F(-1, 2)), G(1)]
                and c["value"] == F(-1, 4), str(c))
        W = herm_rank_one(c["witness"])
        _expect(herm_is_effect(W) and imaginary_leak(W) == F(-1, 5), "witness effect")
        _expect(imaginary_leak(gmatrix(identity(2))) == 1, "leak not unital")
        return ("imaginary leak: the non-Hermitian R represents v; the recovered matrix is its "
                "Hermitian part, not PSD, witness (-i/2, 1) value -1/4, v = -1/5")

    def zeta12():
        r = zeta12_report()
        _expect(r["operator_rank"] == 8 and r["kernel_spanned_by_N0_N1"], str(r))
        _expect(r["linear_invariants_rank"] == 4 and r["unit_relation"], str(r))
        _expect(r["norms_vplus"] == (7, 4) and r["norms_vminus"] == (7, -4), str(r))
        _expect(r["norms_vplus_sq"] == (97, 56) and r["norms_vminus_sq"] == (97, -56), str(r))
        _expect(r["R11"] == (11, 3) and r["sigma_vplus_is_vminus"], str(r))
        _expect(r["galois_fixes_N0_negates_N1"] and r["phase_blind"], str(r))
        _expect(r["minor_formulas"] and r["positive_definite_iff"], str(r))
        _expect(r["minors_R11"] == [1, F(3, 4), F(1, 2), F(1, 4)], str(r))
        return "Z[zeta12]: rank 8 of 10, kernel span(N0, N1), minors, Galois flips N1"

    def powers():
        t = power_table()
        _expect([r["p"] for r in t if r["frame_additive"]] == [2], "frame")
        _expect([r["p"] for r in t if r["context_free"]] == [2], "context")
        _expect([r["p"] for r in t if r["i3_111"] == 0] == [1, 2], "i3 unit triple")
        _expect([r["p"] for r in t if r["i3_11m1"] == 0] == [2], "i3 mixed triple")
        _expect(t[3]["i3_111"] == 36, "quartic I3")
        return "p = 1..16: frame and context select p = 2; I3(1,1,1) = 0 at p = 1, 2"

    def d2_fit():
        r = first_power_fit()
        _expect(r["weights"] == {"e": 1, "r": F(3, 7), "s": F(4, 7)}, str(r))
        _expect(r["fit"] == [[1, F(1, 14)], [F(1, 14), 0]] and r["det"] == F(-1, 196), str(r))
        _expect(r["fit_on_s"] == F(124, 175) and r["system"] is None, str(r))
        return "d = 2 first power: fit [[1, 1/14], [1/14, 0]], det -1/196, misses s"

    return [("trace_form_n2_born", lambda: born(2, RHO2)),
            ("trace_form_n3_born", lambda: born(3, RHO3)),
            ("control_square_not_additive", square),
            ("control_linear_not_positive", bad_linear),
            ("control_unit_dropped", unit_drop),
            ("hermitian_trace_form_born", hermitian),
            ("control_imaginary_leak", leak),
            ("zeta12_readout_cone", zeta12),
            ("power_table", powers),
            ("d2_first_power_fit", d2_fit)]


def _refusal_cases():
    return [
        ("refusal:float_entry", lambda: matrix([[0.5, 0], [0, 0.5]])),
        ("refusal:non_square", lambda: matrix([[1, 0]])),
        ("refusal:non_symmetric_psd", lambda: psd_certificate([[1, 1], [0, 1]])),
        ("refusal:non_effect_in_certificate",
         lambda: born_certificate(born_valuation(RHO2), 2, [[[2, 0], [0, 0]]])),
        ("refusal:nonpositive_bound", lambda: extend(square_valuation, identity(2), 0)),
        ("refusal:bound_too_small", lambda: extend(square_valuation, mscale(F(5), identity(2)), 1)),
        ("refusal:non_hermitian", lambda: herm_psd_certificate([[G(1), I], [I, G(1)]])),
        ("refusal:pair_sum_not_effect",
         lambda: additive_on(square_valuation, [(identity(2), identity(2))])),
        ("refusal:zero_power", lambda: power_rule([[1, 0], [0, 1]], [1, 0], 0)),
        ("refusal:non_orthonormal_context", lambda: power_rule([[1, 0], [1, 1]], [1, 0], 1)),
        ("refusal:zero_vector_rank_one", lambda: rank_one_effect([0, 0])),
    ]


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
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: "
              f"{'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
