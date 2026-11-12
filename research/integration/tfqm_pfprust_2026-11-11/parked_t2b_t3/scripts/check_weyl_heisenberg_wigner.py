#!/usr/bin/env python3
"""Exact replays for the Weyl-Heisenberg, discrete Wigner and Clifford slice beyond the
Lean module lean4/WitnessedDifference/WeylHeisenbergWigner.lean. Every figure is
FINITE_COMPUTATION over exact cyclotomic fields Q(zeta_N) (Fraction coefficients modulo
the cyclotomic polynomial) or over the integers; no floats are used.

Sources (read-only references, reconstructed from the stated claims; nothing is copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120: code/rust/core_lie_theory/src/heisenberg.rs
  (WeylHeisenberg, displaced_parity, reconstruct_operator, intertwiner_from_clock_seed,
  FiniteHeisenberg, prime_characteristic_ccr, trace_obstruction),
  code/rust/tests/core_lie_theory/heisenberg.rs, weyl_intertwiner.rs,
  twisted_abelian_algebra.rs and clifford_regression.rs,
  code/rust/core_lie_theory/src/twisted_abelian_algebra.rs and pauli_symplectic.rs,
  code/rust/core_quantum_physics/src/wigner.rs, the qutrit part of
  code/rust/core_quantum_physics/src/quantum_import_finite_maps/finite_qm_expressibility_and_measurement.rs
  and code/rust/tests/core_quantum_physics/groups_completion.rs (stabilizer marginals).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/python/src/qm/heisenberg_unique.py
  (the Schroedinger group law), code/python/src/qm/page_wootters.py (Z3 Wigner),
  code/python/src/qm/context_parity.py (Weyl commutator census),
  code/python/src/qm/weyl_ccr_residual.py and norm_frontier.py (CCR boundary and defect).

Reused Omega code: `cyclotomic`, `poly_mod` from scripts/check_tsirelson_sos.py.

Cases.
 1. Weyl laws in d = 3 and d = 5 (D(a,b) = tau^(ab) X^a Z^b from dense powers): dagger,
    product law tau^(bc - ae), trace orthogonality, reconstruction of every matrix unit.
 2. Even d: labels have period 2d; D(5,1) = -D(1,1) in d = 4 (Q(zeta_8)), D(7,1) = -D(1,1)
    in d = 6 (Q(zeta_12)); the dagger law over labels mod 2d; d = 6 matrix units.
 3. Commutator census: X^a Z^b = Z^b X^a exactly when d | ab (d = 3, 4, 5, 6).
 4. Finite Heisenberg group H(F_p), p = 3, 5, cocycle (1/2) omega: the monomial
    Schroedinger action satisfies the group law for every central character c.
 5. Weyl intertwiner from a clock seed: U e_k = X'^k v, checked in d = 3 (identity) and in
    d = 6 with the rational rotation (3/5, -4/5; 4/5, 3/5).
 6. Gross phase space at p = 5: Hermitian, trace 1, Tr(A A') = 5 delta, sum = 5 I,
    covariance under the 25 displacements; |0> nonnegative rational; the odd state
    (|1> - |4>)/sqrt 2 has W(0,0) = -1/5, a non-rational value, total 1.
 7. Stabilizer Wigner functions at p = 3, 5, 7 (p(p+1) states): nonnegative rational,
    sum 1; at p = 3, 5 every line marginal equals the Born probability of the matching
    stabilizer projector.
 8. Qutrit extras: 4 MUBs (overlap 1/3), 3 sum W_rho W_sigma = Tr(rho sigma) on all pairs
    with the magic state, the Fourier covariance F* A(q,p) F = 3 A(p,-q), the magic state
    (min -1/9, sum |W| - 1 = 4/9, 3 sum W^2 = 1), |0> - |1> (W(2,0) = -1/3, marginals).
 9. Sp(4, F2): closing H, S, SWAP, CX gives 720 form-preserving matrices, equal to the
    filter of all 65536; Sp(2, F2) = 6 both ways; the cited order formula agrees.
10. One-qubit Clifford group over Q(zeta_8): H and S generate 192 elements, each sends
    X, Z to Paulis up to sign; the induced map onto Sp(2, F2) has 6 fibres of 32 and is
    multiplicative on H, S.
11. Twisted group algebra of Z6 x Z6, alpha_k(g,h) = zeta_6^(k g1 h2): cocycle identity,
    center = radical of sizes 36, 1, 4, 9, 4, 1, generator witnesses; rephasing the
    Z2 x Z2 Pauli cocycle keeps the commutator phases; the primitive twist realised by
    X^a Z^b in Q(zeta_12) (all products, stars, trace orthogonality). The block profile
    (center dimension, block size) is a cited theorem, only its arithmetic is checked.
12. Cyclic Weyl classes in Z6 x Z6: 12 cyclic subgroups of order 6, each isotropic;
    24 triples meet pairwise only in 0, no quadruple. Not a statement about MUB(6).
13. Characteristic p: [D, X] = I modulo p for p = 2..12 (composite moduli included) and
    D X - X D = I - p E over the integers.
14. CCR defect: for explicit integer and rational pairs, Tr R = -n lambda, the diagonal L1
    bound n |lambda| <= sum |R_ii| and the Frobenius bound sum |R_ij|^2 >= n lambda^2.

Refusals: a non-primitive root, an even d without a 2d-th root, the intertwiner premises
(rescaled seed, wrong eigenvector, (Z', Z'), the identity as seed, the period -X, a wrong
eigenvalue seed in d = 2, the doubled representation on C^4), a non-prime Heisenberg
modulus and a cocycle without the factor 1/2, a non-unitary 2H and the non-Clifford T gate,
a non-symplectic matrix, a non-cocycle, a non-normalised and a nonabelian table, a
non-Hermitian state, the rational projection of an irrational Wigner value, and a
characteristic-p model of size 1.

Usage: python3 scripts/check_weyl_heisenberg_wigner.py [--json]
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
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_TS_PATH = ROOT / "scripts/check_tsirelson_sos.py"
_spec = importlib.util.spec_from_file_location("_tsirelson_for_weyl", _TS_PATH)
_ts = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_ts)
cyclotomic = _ts.cyclotomic   # integer cyclotomic polynomial, reused
poly_mod = _ts.poly_mod


class Refusal(Exception):
    """An input or a certificate was rejected."""


class CheckFailed(Exception):
    """A computed value differs from the stated one."""


def need(cond, detail="check failed"):
    """An explicit check that `python3 -O` keeps, unlike `assert`."""
    if not cond:
        raise CheckFailed(detail if isinstance(detail, str) else repr(detail))


# ---------------------------------------------------------------- Q(zeta_N)
class Field:
    """Q(zeta_N) as coefficient tuples in the power basis modulo Phi_N."""

    def __init__(self, n):
        if type(n) is not int or n < 1:
            raise Refusal("conductor must be a positive int")
        self.n = n
        self.phi = cyclotomic(n)
        self.deg = len(self.phi) - 1
        self.hi = [self._red([0] * k + [1]) for k in range(2 * self.deg)]
        self.pw = [self._red([0] * k + [1]) for k in range(n)]

    def _red(self, coeffs):
        r = poly_mod(coeffs, self.phi)
        return tuple(r) + (0,) * (self.deg - len(r))

    def zero(self):
        return (0,) * self.deg

    def one(self):
        return self.pw[0]

    def zeta(self, k):
        return self.pw[k % self.n]

    def rat(self, q):
        return (Fraction(q),) + (0,) * (self.deg - 1)

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def neg(self, a):
        return tuple(-x for x in a)

    def scale(self, q, a):
        return tuple(q * x for x in a)

    def mul(self, a, b):
        d = self.deg
        out = [0] * (2 * d - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    if y:
                        out[i + j] += x * y
        res = out[:d]
        for k in range(d, 2 * d - 1):
            c = out[k]
            if c:
                h = self.hi[k]
                for t in range(d):
                    if h[t]:
                        res[t] += c * h[t]
        return tuple(res)

    def conj(self, a):
        out = [0] * self.deg
        for k, c in enumerate(a):
            if c:
                p = self.pw[(-k) % self.n]
                for t in range(self.deg):
                    if p[t]:
                        out[t] += c * p[t]
        return tuple(out)

    def power(self, a, k):
        r = self.one()
        for _ in range(k):
            r = self.mul(r, a)
        return r

    def is_rational(self, a):
        return all(x == 0 for x in a[1:])

    def has_order(self, x, m):
        if self.power(x, m) != self.one():
            return False
        return all(self.power(x, k) != self.one() for k in range(1, m) if m % k == 0)


# ---------------------------------------------------------------- matrices
def meye(F, d):
    return [[F.one() if i == j else F.zero() for j in range(d)] for i in range(d)]


def mzero(F, r, c):
    return [[F.zero() for _ in range(c)] for _ in range(r)]


def mm(F, A, B):
    z = F.zero()
    rows, inner, cols = len(A), len(B), len(B[0])
    if len(A[0]) != inner:
        raise Refusal("shape mismatch in a product")
    out = [[z] * cols for _ in range(rows)]
    for i in range(rows):
        row = out[i]
        for k in range(inner):
            a = A[i][k]
            if a != z:
                Bk = B[k]
                for j in range(cols):
                    if Bk[j] != z:
                        row[j] = F.add(row[j], F.mul(a, Bk[j]))
    return out


def madd(F, A, B):
    return [[F.add(x, y) for x, y in zip(r, s)] for r, s in zip(A, B)]


def mscale(F, c, A):
    return [[F.mul(c, x) for x in r] for r in A]


def mdag(F, A):
    return [[F.conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def mtr(F, A):
    t = F.zero()
    for i in range(len(A)):
        t = F.add(t, A[i][i])
    return t


def mpow(F, A, k):
    R = meye(F, len(A))
    for _ in range(k):
        R = mm(F, R, A)
    return R


def mneg(F, A):
    return [[F.neg(x) for x in r] for r in A]


def is_unitary(F, U):
    d = len(U)
    if any(len(r) != d for r in U):
        return False
    I = meye(F, d)
    D = mdag(F, U)
    return mm(F, D, U) == I and mm(F, U, D) == I


# ---------------------------------------------------------------- Weyl systems
class Weyl:
    """X e_j = e_(j+1), Z e_j = omega^j e_j, D(a,b) = tau^(ab) X^a Z^b, tau^2 = omega.
    Odd d: tau = omega^((d+1)/2), labels mod d. Even d: tau of order 2d, labels mod 2d."""

    def __init__(self, F, d, omega, tau=None):
        if type(d) is not int or d < 2:
            raise Refusal("dimension must be an int >= 2")
        if not F.has_order(omega, d):
            raise Refusal(f"omega does not have primitive order {d}")
        if tau is None:
            if d % 2 == 0:
                raise Refusal("even dimension needs a declared 2d-th root tau")
            tau = F.power(omega, (d + 1) // 2)
        self.L = d if d % 2 else 2 * d
        if F.mul(tau, tau) != omega or not F.has_order(tau, self.L):
            raise Refusal("tau must satisfy tau^2 = omega with order of the label period")
        self.F, self.d, self.omega, self.tau = F, d, omega, tau
        self.X = [[F.one() if r == (c + 1) % d else F.zero() for c in range(d)] for r in range(d)]
        self.Z = [[F.power(omega, c) if r == c else F.zero() for c in range(d)] for r in range(d)]
        self._xp = [mpow(F, self.X, a) for a in range(d)]
        self._zp = [mpow(F, self.Z, b) for b in range(d)]
        self._cache = {}

    def disp(self, a, b):
        a, b = a % self.L, b % self.L
        if (a, b) not in self._cache:
            F = self.F
            ph = F.power(self.tau, (a * b) % self.L)
            self._cache[(a, b)] = mscale(F, ph, mm(F, self._xp[a % self.d], self._zp[b % self.d]))
        return self._cache[(a, b)]

    def phase(self, a, b, c, e):
        return self.F.power(self.tau, (b * c - a * e) % self.L)

    def reconstruct(self, A):
        F, d = self.F, self.d
        out = mzero(F, d, d)
        for a in range(d):
            for b in range(d):
                D = self.disp(a, b)
                coef = F.scale(Fraction(1, d), mtr(F, mm(F, mdag(F, D), A)))
                if coef != F.zero():
                    out = madd(F, out, mscale(F, coef, D))
        return out

    def parity(self):
        F, d = self.F, self.d
        return [[F.one() if r == (d - c) % d else F.zero() for c in range(d)] for r in range(d)]

    def phase_point(self, q, p):
        F = self.F
        D = self.disp(q, p)
        return mm(F, mm(F, D, self.parity()), mdag(F, D))


def matrix_unit(F, d, r, c):
    M = mzero(F, d, d)
    M[r][c] = F.one()
    return M


def intertwiner(w, Xp, Zp, seed):
    """U with columns seed, X' seed, ..., after the premise checks of the source."""
    F, d = w.F, w.d
    if (len(Xp) != d or any(len(r) != d for r in Xp) or len(Zp) != d
            or any(len(r) != d for r in Zp) or len(seed) != d or any(len(r) != 1 for r in seed)):
        raise Refusal("expected d x d operators and a d x 1 seed")
    if not is_unitary(F, Xp) or not is_unitary(F, Zp):
        raise Refusal("operators must be unitary")
    if mm(F, Zp, Xp) != mscale(F, w.omega, mm(F, Xp, Zp)):
        raise Refusal("Z'X' = omega X'Z' fails")
    if mpow(F, Xp, d) != meye(F, d):
        raise Refusal("X'^d = I fails")
    if mm(F, Zp, seed) != seed or mm(F, mdag(F, seed), seed) != meye(F, 1):
        raise Refusal("seed is not a normalised clock eigenvector at eigenvalue one")
    cols, v = [], seed
    for _ in range(d):
        cols.append([r[0] for r in v])
        v = mm(F, Xp, v)
    U = [[cols[c][r] for c in range(d)] for r in range(d)]
    if not is_unitary(F, U) or mm(F, Xp, U) != mm(F, U, w.X) or mm(F, Zp, U) != mm(F, U, w.Z):
        raise Refusal("constructed intertwiner failed exact verification")
    return U


# ---------------------------------------------------------------- Wigner functions
def quad(F, psi, A):
    """<psi| A |psi> for a vector psi (list of field elements)."""
    t = F.zero()
    for r, pr in enumerate(psi):
        if pr != F.zero():
            cr = F.conj(pr)
            for c, pc in enumerate(psi):
                if A[r][c] != F.zero() and pc != F.zero():
                    t = F.add(t, F.mul(cr, F.mul(A[r][c], pc)))
    return t


def vnorm(F, psi):
    n = quad(F, psi, meye(F, len(psi)))
    if not F.is_rational(n) or n[0] <= 0:
        raise Refusal("norm must be a positive rational")
    return Fraction(n[0])


def wigner_vec(w, psi, ops):
    F, p = w.F, w.d
    n = vnorm(F, psi)
    return {u: F.scale(Fraction(1, p) / n, quad(F, psi, A)) for u, A in ops.items()}


def wigner_rho(w, rho, ops):
    F, p = w.F, w.d
    if mdag(F, rho) != rho:
        raise Refusal("state must be Hermitian")
    out = {}
    for u, A in ops.items():
        v = F.scale(Fraction(1, p), mtr(F, mm(F, rho, A)))
        if F.conj(v) != v:
            raise Refusal("a Wigner value is not real")
        out[u] = v
    return out


def rational_table(F, table):
    if not all(F.is_rational(v) for v in table.values()):
        raise Refusal("a real cyclotomic Wigner value is not rational")
    return {u: v[0] for u, v in table.items()}


def stabilizer_vectors(w):
    F, p = w.F, w.d
    vecs = [[F.one() if x == k else F.zero() for x in range(p)] for k in range(p)]
    for s in range(p):
        for k in range(p):
            vecs.append([F.power(w.omega, (s * x * x + k * x) % p) for x in range(p)])
    return vecs


# ---------------------------------------------------------------- F2 symplectic
def f2_mul(A, B, n):
    return tuple(sum(A[i * n + k] & B[k * n + j] for k in range(n)) & 1
                 for i in range(n) for j in range(n))


def preserves_form(M, q):
    n = 2 * q
    for i in range(n):
        for j in range(n):
            v = 0
            for k in range(q):
                v ^= (M[k * n + i] & M[(q + k) * n + j]) ^ (M[(q + k) * n + i] & M[k * n + j])
            if v != int((i < q and j == i + q) or (j < q and i == j + q)):
                return False
    return True


def symplectic(q, data):
    data = tuple(data)
    if len(data) != 4 * q * q or any(b not in (0, 1) for b in data):
        raise Refusal("invalid symplectic shape")
    if not preserves_form(data, q):
        raise Refusal("matrix does not preserve the binary symplectic form")
    return data


def closure(gens, one, mul, key, bound):
    """Breadth-first closure under right multiplication by the generators."""
    seen = {key(one): one}
    frontier = [one]
    while frontier:
        nxt = []
        for x in frontier:
            for g in gens:
                y = mul(x, g)
                k = key(y)
                if k not in seen:
                    seen[k] = y
                    nxt.append(y)
                    if len(seen) > bound:
                        raise Refusal("closure exceeds its bound")
        frontier = nxt
    return list(seen.values())


def symplectic_order(n):
    v = 2 ** (n * n)
    for j in range(1, n + 1):
        v *= 4 ** j - 1
    return v


# ---------------------------------------------------------------- one-qubit Clifford
Z8 = Field(8)
SQRT2 = Z8.sub(Z8.zeta(1), Z8.zeta(3))
I8 = Z8.zeta(2)


def paulis():
    F, o, z = Z8, Z8.one(), Z8.zero()
    return {(0, 0): [[o, z], [z, o]], (1, 0): [[z, o], [o, z]],
            (0, 1): [[o, z], [z, F.neg(o)]], (1, 1): [[z, F.neg(I8)], [I8, z]]}


def clifford_to_symplectic(U):
    F = Z8
    if not is_unitary(F, U):
        raise Refusal("matrix is not unitary")
    P = paulis()
    Ud = mdag(F, U)
    labels = []
    for g in ((1, 0), (0, 1)):
        img = mm(F, mm(F, U, P[g]), Ud)
        hit = [lab for lab, M in P.items() if M == img or mneg(F, M) == img]
        if not hit:
            raise Refusal("conjugation does not preserve the Pauli group")
        labels.append(hit[0])
    (x0, z0), (x1, z1) = labels
    return symplectic(1, (x0, x1, z0, z1))


def hadamard():
    s = Z8.scale(Fraction(1, 2), SQRT2)
    return [[s, s], [s, Z8.neg(s)]]


def phase_gate():
    return [[Z8.one(), Z8.zero()], [Z8.zero(), I8]]


# ---------------------------------------------------------------- twisted algebras
def square_group(n):
    return [[((g // n + h // n) % n) * n + (g % n + h % n) % n for h in range(n * n)]
            for g in range(n * n)]


def twisted_algebra(F, table, alpha):
    """Validated twisted group algebra of a finite abelian group; returns the radical."""
    n = len(table)
    if n == 0 or any(len(r) != n for r in table) or any(x not in range(n) for r in table for x in r):
        raise Refusal("invalid group table")
    if len(alpha) != n or any(len(r) != n for r in alpha):
        raise Refusal("cocycle table must be square with the group order")
    ids = [e for e in range(n) if all(table[e][g] == g == table[g][e] for g in range(n))]
    if len(ids) != 1:
        raise Refusal("no unique identity")
    e = ids[0]
    for g in range(n):
        if alpha[e][g] != F.one() or alpha[g][e] != F.one():
            raise Refusal(f"cocycle not normalised at {g}")
        for h in range(n):
            if table[g][h] != table[h][g]:
                raise Refusal("group is nonabelian")
            if F.mul(alpha[g][h], F.conj(alpha[g][h])) != F.one():
                raise Refusal("cocycle value not unitary")
    for g in range(n):
        for h in range(n):
            gh = table[g][h]
            for k in range(n):
                if F.mul(alpha[g][h], alpha[gh][k]) != F.mul(alpha[h][k], alpha[g][table[h][k]]):
                    raise Refusal(f"cocycle identity fails at {(g, h, k)}")
    radical = [g for g in range(n) if all(alpha[g][h] == alpha[h][g] for h in range(n))]
    return e, radical


def commutator_phase(F, alpha, g, h):
    return F.mul(alpha[g][h], F.conj(alpha[h][g]))


# ---------------------------------------------------------------- Heisenberg group
def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def heis_mul(g1, g2, p, half=True):
    q1, r1, z1 = g1
    q2, r2, z2 = g2
    inv2 = (p + 1) // 2 if half else 1
    return ((q1 + q2) % p, (r1 + r2) % p, (z1 + z2 + inv2 * (q1 * r2 - r1 * q2)) % p)


def heis_action(g, x, p, c):
    q, r, z = g
    return ((x + q) % p, (c * (z - r * x - ((p + 1) // 2) * q * r)) % p)


def heis_law(p, c, half=True):
    if type(p) is not int or p < 3 or not is_prime(p):
        raise Refusal("modulus must be an odd prime")
    els = [(q, r, z) for q in range(p) for r in range(p) for z in range(p)]
    for g in els:
        for h in els:
            gh = heis_mul(g, h, p, half)
            for x in range(p):
                y, b = heis_action(h, x, p, c)
                zz, a = heis_action(g, y, p, c)
                if heis_action(gh, x, p, c) != (zz, (a + b) % p):
                    raise Refusal(f"group law fails at {(g, h, x)}")
    return True


# ---------------------------------------------------------------- characteristic p
def char_p_model(p):
    if type(p) is not int or p < 2:
        raise Refusal("modulus must be an int >= 2")
    X = [[1 if r == c + 1 else 0 for c in range(p)] for r in range(p)]
    D = [[c if c == r + 1 else 0 for c in range(p)] for r in range(p)]
    def prod(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(p)) for j in range(p)] for i in range(p)]
    DX, XD = prod(D, X), prod(X, D)
    return [[DX[i][j] - XD[i][j] for j in range(p)] for i in range(p)]


def residual(Q, P, lam):
    n = len(Q)
    def prod(A, B):
        return [[sum(A[i][k] * B[k][j] for k in range(n)) for j in range(n)] for i in range(n)]
    QP, PQ = prod(Q, P), prod(P, Q)
    return [[QP[i][j] - PQ[i][j] - (lam if i == j else 0) for j in range(n)] for i in range(n)]


# ---------------------------------------------------------------- cases
def case_weyl_laws():
    out = []
    for d in (3, 5):
        F = Field(d)
        w = Weyl(F, d, F.zeta(1))
        need(mm(F, w.Z, w.X) == mscale(F, w.omega, mm(F, w.X, w.Z)))
        need(mpow(F, w.X, d) == meye(F, d) and mpow(F, w.Z, d) == meye(F, d))
        labels = [(a, b) for a in range(d) for b in range(d)]
        for (a, b) in labels:
            U = w.disp(a, b)
            need(mdag(F, U) == w.disp(-a, -b))
            for (c, e) in labels:
                V = w.disp(c, e)
                need(mm(F, U, V) == mscale(F, w.phase(a, b, c, e), w.disp(a + c, b + e)))
                tr = mtr(F, mm(F, mdag(F, U), V))
                need(tr == F.rat(d if (a, b) == (c, e) else 0))
        for r in range(d):
            for c in range(d):
                E = matrix_unit(F, d, r, c)
                need(w.reconstruct(E) == E)
        out.append(f"d={d}: {d * d} labels, {d ** 4} products, {d * d} units rebuilt")
    # the former negative half-phase convention loses the dagger law (d = 5)
    F = Field(5)
    w = Weyl(F, 5, F.zeta(1))
    wrong = mscale(F, F.zeta(-1), w.disp(1, 1))
    wrong_neg = mscale(F, F.zeta(-1), w.disp(-1, -1))
    need(mdag(F, wrong) != wrong_neg)
    return "; ".join(out) + "; zeta^-1 rescaling breaks the dagger law"


def case_even_winding():
    F8 = Field(8)
    w4 = Weyl(F8, 4, F8.zeta(2), F8.zeta(1))
    need(w4.disp(5, 1) == mneg(F8, w4.disp(1, 1)))
    for a in range(8):
        for b in range(8):
            need(mdag(F8, w4.disp(a, b)) == w4.disp(-a, -b))
    F12 = Field(12)
    w6 = Weyl(F12, 6, F12.zeta(2), F12.zeta(1))
    need(w6.disp(7, 1) == mneg(F12, w6.disp(1, 1)))
    need(w6.disp(7, 1) != w6.disp(1, 1))
    for r in range(6):
        for c in range(6):
            E = matrix_unit(F12, 6, r, c)
            need(w6.reconstruct(E) == E)
    return "d=4: D(5,1) = -D(1,1), dagger law on 64 labels mod 8; d=6: D(7,1) = -D(1,1), 36 units rebuilt"


def case_commutator_census():
    rows = []
    for d, N in ((3, 3), (4, 4), (5, 5), (6, 6)):
        F = Field(N)
        X = [[F.one() if r == (c + 1) % d else F.zero() for c in range(d)] for r in range(d)]
        Z = [[F.zeta((N // d) * c) if r == c else F.zero() for c in range(d)] for r in range(d)]
        for a in range(d):
            for b in range(d):
                Xa, Zb = mpow(F, X, a), mpow(F, Z, b)
                commute = mm(F, Xa, Zb) == mm(F, Zb, Xa)
                need(commute == ((a * b) % d == 0), (d, a, b))
        rows.append(d)
    return f"X^a Z^b = Z^b X^a iff d | ab for d in {rows}"


def case_heisenberg_law():
    for p in (3, 5):
        for c in range(p):
            heis_law(p, c)
        qr = heis_mul((1, 0, 0), (0, 1, 0), p)
        rq = heis_mul((0, 1, 0), (1, 0, 0), p)
        need((qr[2] - rq[2]) % p == 1)
    return "group law for p = 3 (27^2 pairs) and p = 5 (125^2 pairs), every character c; [q, r] has z = 1"


def _rotation_u(F, d):
    U = meye(F, d)
    for (r, c, n) in ((0, 0, 3), (0, 1, -4), (1, 0, 4), (1, 1, 3)):
        U[r][c] = F.rat(Fraction(n, 5))
    return U


def _d6_setup():
    F = Field(12)
    w = Weyl(F, 6, F.zeta(2), F.zeta(1))
    U = _rotation_u(F, 6)
    Ud = mdag(F, U)
    Xp = mm(F, mm(F, U, w.X), Ud)
    Zp = mm(F, mm(F, U, w.Z), Ud)
    seed = [[U[r][0]] for r in range(6)]
    return F, w, U, Xp, Zp, seed


def case_intertwiner():
    F3 = Field(3)
    w3 = Weyl(F3, 3, F3.zeta(1))
    seed = [[F3.one()], [F3.zero()], [F3.zero()]]
    need(intertwiner(w3, w3.X, w3.Z, seed) == meye(F3, 3))
    F, w, U, Xp, Zp, seed6 = _d6_setup()
    need(intertwiner(w, Xp, Zp, seed6) == U)
    return "d=3 identity seed gives U = I; d=6 rotation (3/5, -4/5; 4/5, 3/5) reconstructed exactly"


def _gross5():
    F = Field(5)
    w = Weyl(F, 5, F.zeta(1))
    ops = {(q, p): w.phase_point(q, p) for q in range(5) for p in range(5)}
    return F, w, ops


def case_gross_p5():
    F, w, ops = _gross5()
    I5 = meye(F, 5)
    total = mzero(F, 5, 5)
    for (q, p), A in ops.items():
        need(mdag(F, A) == A and mtr(F, A) == F.one())
        mono = [[F.power(w.omega, (2 * p * ((q - j) % 5)) % 5) if r == (2 * q - j) % 5 else F.zero()
                 for j in range(5)] for r in range(5)]
        need(mono == A)
        total = madd(F, total, A)
    need(total == mscale(F, F.rat(5), I5))
    keys = list(ops)
    for u in keys:
        for v in keys:
            need(mtr(F, mm(F, ops[u], ops[v])) == F.rat(5 if u == v else 0))
    for q0 in range(5):
        for p0 in range(5):
            D = w.disp(q0, p0)
            Dd = mdag(F, D)
            for (q, p), A in ops.items():
                need(mm(F, mm(F, D, A), Dd) == ops[((q + q0) % 5, (p + p0) % 5)])
    rho0 = mzero(F, 5, 5)
    rho0[0][0] = F.one()
    t0 = rational_table(F, wigner_rho(w, rho0, ops))
    need(all(v >= 0 for v in t0.values()) and sum(t0.values()) == 1)
    rhoM = _magic5(F)
    tM = wigner_rho(w, rhoM, ops)
    need(tM[(0, 0)] == F.rat(Fraction(-1, 5)))
    need(any(not F.is_rational(v) for v in tM.values()))
    s = F.zero()
    for v in tM.values():
        s = F.add(s, v)
    need(s == F.one())
    return "25 operators: Hermitian, trace 1, Tr(AA') = 5 delta, sum = 5I, covariant; |0> nonnegative; W_M(0,0) = -1/5, irrational values, total 1"


def _magic5(F):
    rho = mzero(F, 5, 5)
    rho[1][1] = rho[4][4] = F.rat(Fraction(1, 2))
    rho[1][4] = rho[4][1] = F.rat(Fraction(-1, 2))
    return rho


def case_stabilizer_wigner():
    out = []
    for p in (3, 5, 7):
        F = Field(p)
        w = Weyl(F, p, F.zeta(1))
        ops = {(q, s): w.phase_point(q, s) for q in range(p) for s in range(p)}
        vecs = stabilizer_vectors(w)
        need(len(vecs) == p * (p + 1))
        dirs = [(0, 1)] + [(1, b) for b in range(p)]
        projs = {}
        if p <= 5:
            for (a, b) in dirs:
                for k in range(p):
                    P = mzero(F, p, p)
                    for t in range(p):
                        P = madd(F, P, mscale(F, F.zeta(-k * t), w.disp(t * a, t * b)))
                    projs[(a, b, k)] = mscale(F, F.rat(Fraction(1, p)), P)
        for psi in vecs:
            tab = rational_table(F, wigner_vec(w, psi, ops))
            need(all(v >= 0 for v in tab.values()) and sum(tab.values()) == 1)
            if projs:
                n = vnorm(F, psi)
                for (a, b, k), P in projs.items():
                    marg = sum(v for (q, s), v in tab.items() if (q * b - s * a) % p == k)
                    prob = quad(F, psi, P)
                    need(F.is_rational(prob) and prob[0] / n == marg)
        out.append(f"p={p}: {len(vecs)} states" + (", all line marginals" if projs else ""))
    return "; ".join(out)


def _qutrit():
    F = Field(3)
    w = Weyl(F, 3, F.zeta(1))
    ops = {(q, p): w.phase_point(q, p) for q in range(3) for p in range(3)}
    return F, w, ops


def case_qutrit_extras():
    F, w, ops = _qutrit()
    # the phase points agree with A(q,p)_(x,y) = [x + y = 2q] omega^(p(x - y))
    for (q, p), A in ops.items():
        alt = [[F.zeta(p * (x - y)) if (x + y) % 3 == (2 * q) % 3 else F.zero() for y in range(3)]
               for x in range(3)]
        need(alt == A)
        need(mm(F, A, A) == meye(F, 3))
    vecs = stabilizer_vectors(w)
    bases = [vecs[0:3], vecs[3:6], vecs[6:9], vecs[9:12]]

    def ip(u, v):
        t = F.zero()
        for x, y in zip(u, v):
            t = F.add(t, F.mul(F.conj(x), y))
        return t
    for i, B in enumerate(bases):
        for u, v in combinations(B, 2):
            need(ip(u, v) == F.zero())
        for C in bases[i + 1:]:
            for u in B:
                for v in C:
                    o = F.mul(F.conj(ip(u, v)), ip(u, v))
                    need(F.is_rational(o) and o[0] / (vnorm(F, u) * vnorm(F, v)) == Fraction(1, 3))
    magic = [F.one(), F.one(), F.neg(F.one())]
    states = vecs + [magic]
    tabs = [rational_table(F, wigner_vec(w, s, ops)) for s in states]
    for (s, ts), (t, tt) in combinations(list(zip(states, tabs)), 2):
        o = F.mul(F.conj(ip(s, t)), ip(s, t))
        born = o[0] / (vnorm(F, s) * vnorm(F, t))
        need(3 * sum(ts[u] * tt[u] for u in ts) == born)
    Fg = [[F.zeta(x * y) for y in range(3)] for x in range(3)]
    Fd = mdag(F, Fg)
    for (q, p), A in ops.items():
        need(mm(F, mm(F, Fd, A), Fg) == mscale(F, F.rat(3), ops[(p, (-q) % 3)]))
    tm = tabs[-1]
    vals = list(tm.values())
    need(tm[(0, 0)] == Fraction(-1, 9) and min(vals) == Fraction(-1, 9))
    need(sum(abs(v) for v in vals) - 1 == Fraction(4, 9))
    need(sum(v for v in vals if v < 0) == Fraction(-2, 9))
    need(3 * sum(v * v for v in vals) == 1 and sum(vals) == 1)
    minus = [F.one(), F.neg(F.one()), F.zero()]
    tn = rational_table(F, wigner_vec(w, minus, ops))
    need(tn[(2, 0)] == Fraction(-1, 3) and sum(abs(v) for v in tn.values()) - 1 == Fraction(2, 3))
    pos = [sum(tn[(q, p)] for p in range(3)) for q in range(3)]
    mom = [sum(tn[(q, p)] for q in range(3)) for p in range(3)]
    need(pos == [Fraction(1, 2), Fraction(1, 2), 0] and mom == [0, Fraction(1, 2), Fraction(1, 2)])
    return ("4 MUBs overlap 1/3; Born pairing on 78 pairs; F*AF = 3A(p,-q); magic min -1/9, "
            "sum|W|-1 = 4/9, negatives -2/9; |0>-|1>: W(2,0) = -1/3, marginals (1/2,1/2,0), (0,1/2,1/2)")


def case_sp4():
    h = symplectic(2, [0, 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1])
    s = symplectic(2, [1, 0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1])
    swap = symplectic(2, [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 1, 0])
    cx = symplectic(2, [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1])
    one4 = tuple(int(i == j) for i in range(4) for j in range(4))
    g4 = closure([h, s, swap, cx], one4, lambda a, b: f2_mul(a, b, 4), lambda m: m, 720)
    need(len(g4) == 720 and all(preserves_form(m, 2) for m in g4))
    allm = [tuple((k >> t) & 1 for t in range(16)) for k in range(1 << 16)]
    filt = {m for m in allm if preserves_form(m, 2)}
    need(filt == set(g4))
    h2, s2 = symplectic(1, [0, 1, 1, 0]), symplectic(1, [1, 0, 1, 1])
    g2 = closure([h2, s2], (1, 0, 0, 1), lambda a, b: f2_mul(a, b, 2), lambda m: m, 6)
    filt2 = {m for m in (tuple((k >> t) & 1 for t in range(4)) for k in range(16)) if preserves_form(m, 1)}
    need(len(g2) == 6 and set(g2) == filt2)
    need([symplectic_order(n) for n in range(3)] == [1, 6, 720])
    return "Sp(4,F2): closure 720 = filter of 65536; Sp(2,F2): 6 both ways; cited order formula 1, 6, 720 agrees"


def case_clifford_192():
    H, S = hadamard(), phase_gate()
    F = Z8
    need(mm(F, H, H) == meye(F, 2))
    key = lambda m: tuple(x for r in m for x in r)
    group = closure([H, S], meye(F, 2), lambda a, b: mm(F, a, b), key, 192)
    need(len(group) == 192)
    counts = {}
    for U in group:
        lab = clifford_to_symplectic(U)
        counts[lab] = counts.get(lab, 0) + 1
    need(len(counts) == 6 and all(c == 32 for c in counts.values()))
    hi, si = clifford_to_symplectic(H), clifford_to_symplectic(S)
    need(hi == (0, 1, 1, 0) and si == (1, 0, 1, 1))
    need(clifford_to_symplectic(mm(F, H, S)) == f2_mul(hi, si, 2))
    return "192 elements; 6 symplectic images with 32 each; H -> (0,1,1,0), S -> (1,0,1,1), HS multiplicative"


def _sixth_alpha(F6, k):
    return [[F6.zeta(k * (g % 6) * (h // 6)) for h in range(36)] for g in range(36)]


def case_twisted_center():
    F6 = Field(6)
    table = square_group(6)
    sizes = []
    for k in range(6):
        alpha = _sixth_alpha(F6, k)
        e, rad = twisted_algebra(F6, table, alpha)
        need(e == 0)
        need(rad == [g for g in range(36) if (k * (g // 6)) % 6 == 0 and (k * (g % 6)) % 6 == 0])
        for g in range(36):
            witness = any(commutator_phase(F6, alpha, g, h) != F6.one() for h in (6, 1))
            need(witness == (g not in rad))
        sizes.append(len(rad))
        r = len(rad)
        need(36 % r == 0 and isqrt(36 // r) ** 2 == 36 // r)
    need(sizes == [36, 1, 4, 9, 4, 1])
    F4 = Field(4)
    i4 = F4.zeta(1)
    t2 = square_group(2)
    pauli = [[F4.rat(-1 if (g % 2) * (h // 2) else 1) for h in range(4)] for g in range(4)]
    _, rad0 = twisted_algebra(F4, t2, pauli)
    ph = [F4.one(), i4, F4.rat(-1), F4.one()]
    reph = [[F4.mul(F4.mul(F4.mul(ph[g], ph[h]), F4.conj(ph[t2[g][h]])), pauli[g][h]) for h in range(4)]
            for g in range(4)]
    _, rad1 = twisted_algebra(F4, t2, reph)
    need(reph[1][1] != pauli[1][1] and rad0 == rad1)
    need(all(commutator_phase(F4, pauli, g, h) == commutator_phase(F4, reph, g, h)
               for g in range(4) for h in range(4)))
    F12 = Field(12)
    w6 = Weyl(F12, 6, F12.zeta(2), F12.zeta(1))
    alpha = [[F12.zeta(2 * (g % 6) * (h // 6)) for h in range(36)] for g in range(36)]
    _, rad = twisted_algebra(F12, table, alpha)
    need(rad == [0])
    xp = [mpow(F12, w6.X, a) for a in range(6)]
    zp = [mpow(F12, w6.Z, b) for b in range(6)]
    basis = [mm(F12, xp[g // 6], zp[g % 6]) for g in range(36)]
    inv = [table[g].index(0) for g in range(36)]
    for g in range(36):
        need(mdag(F12, basis[g]) == mscale(F12, F12.conj(alpha[inv[g]][g]), basis[inv[g]]))
        Bg = mdag(F12, basis[g])
        for h in range(36):
            need(mm(F12, basis[g], basis[h]) == mscale(F12, alpha[g][h], basis[table[g][h]]))
            need(mtr(F12, mm(F12, Bg, basis[h])) == F12.rat(6 if g == h else 0))
    return ("radicals 36, 1, 4, 9, 4, 1 with generator witnesses; rephased Pauli cocycle keeps the "
            "commutator phases; primitive twist = X^a Z^b in Q(zeta_12) on 1296 pairs; block profile cited")


def case_cyclic_classes_d6():
    F6 = Field(6)
    alpha = _sixth_alpha(F6, 1)
    table = square_group(6)

    def power(g, k):
        x = 0
        for _ in range(k):
            x = table[x][g]
        return x
    classes = set()
    for g in range(36):
        order = next(k for k in range(1, 37) if power(g, k) == 0)
        if order == 6:
            sub = frozenset(power(g, k) for k in range(6))
            need(len(sub) == 6)
            need(all(commutator_phase(F6, alpha, a, b) == F6.one() for a in sub for b in sub))
            classes.add(sub)
    classes = sorted(classes, key=sorted)
    need(len(classes) == 12)
    disj = lambda i, j: classes[i] & classes[j] == {0}
    triples = [t for t in combinations(range(12), 3) if all(disj(a, b) for a, b in combinations(t, 2))]
    quads = [t for t in combinations(range(12), 4) if all(disj(a, b) for a, b in combinations(t, 2))]
    need(len(triples) == 24 and len(quads) == 0)
    return "12 isotropic cyclic subgroups of order 6; 24 pairwise-trivial triples, 0 quadruples"


def case_char_p():
    for p in range(2, 13):
        C = char_p_model(p)
        for r in range(p):
            for c in range(p):
                need((C[r][c] - (1 if r == c else 0)) % p == 0)
                exact = (1 if r == c else 0) - (p if r == c == p - 1 else 0)
                need(C[r][c] == exact)
        need(sum(C[i][i] for i in range(p)) == 0)
    return "[D, X] = I mod p and D X - X D = I - p E over Z for p = 2..12 (4, 6, 8, 9, 10, 12 composite)"


def case_ccr_defect():
    pairs = [
        ([[1, 2], [3, 4]], [[0, 1], [2, 1]], 1),
        ([[0, 1, 0], [0, 0, 1], [0, 0, 0]], [[0, 0, 0], [1, 0, 0], [0, 2, 0]], 3),
        ([[Fraction(1, 2), 0], [1, -1]], [[2, Fraction(1, 3)], [0, 5]], Fraction(-7, 4)),
    ]
    for Q, P, lam in pairs:
        n = len(Q)
        R = residual(Q, P, lam)
        tr = sum(R[i][i] for i in range(n))
        need(tr == -n * lam)
        need(n * abs(lam) <= sum(abs(R[i][i]) for i in range(n)))
        need(sum(x * x for r in R for x in r) >= n * lam * lam)
    return "Tr R = -n lambda, n|lambda| <= sum|R_ii|, ||R||_F^2 >= n lambda^2 on three pairs"


def _valid_cases():
    return [
        ("valid:weyl_laws_d3_d5", case_weyl_laws),
        ("valid:even_d_winding_and_span", case_even_winding),
        ("valid:weyl_commutator_census", case_commutator_census),
        ("valid:heisenberg_group_law", case_heisenberg_law),
        ("valid:weyl_intertwiner", case_intertwiner),
        ("valid:gross_wigner_p5", case_gross_p5),
        ("valid:stabilizer_wigner_p3_p5_p7", case_stabilizer_wigner),
        ("valid:qutrit_wigner_extras", case_qutrit_extras),
        ("valid:sp4_f2_720", case_sp4),
        ("valid:one_qubit_clifford_192", case_clifford_192),
        ("valid:twisted_algebra_centers", case_twisted_center),
        ("valid:cyclic_weyl_classes_d6", case_cyclic_classes_d6),
        ("valid:char_p_ccr", case_char_p),
        ("valid:ccr_defect_bounds", case_ccr_defect),
    ]


def _refusal_cases():
    def nonprimitive_root():
        F = Field(8)
        Weyl(F, 4, F.zeta(4), F.zeta(2))      # -1 has order 2, not 4

    def even_without_tau():
        F = Field(8)
        Weyl(F, 4, F.zeta(2))

    def rescaled_seed():
        F, w, U, Xp, Zp, seed = _d6_setup()
        intertwiner(w, Xp, Zp, [[F.scale(2, r[0])] for r in seed])

    def wrong_eigenvector():
        F, w, U, Xp, Zp, seed = _d6_setup()
        intertwiner(w, Xp, Zp, [[U[r][1]] for r in range(6)])

    def clock_as_shift():
        F, w, U, Xp, Zp, seed = _d6_setup()
        intertwiner(w, Zp, Zp, seed)

    def identity_as_seed():
        F, w, U, Xp, Zp, seed = _d6_setup()
        intertwiner(w, Xp, Zp, meye(F, 6))

    def wrong_period():
        F = Field(3)
        w = Weyl(F, 3, F.zeta(1))
        intertwiner(w, mneg(F, w.X), w.Z, [[F.one()], [F.zero()], [F.zero()]])

    def wrong_eigenvalue_d2():
        F = Field(4)
        w = Weyl(F, 2, F.zeta(2), F.zeta(1))
        intertwiner(w, w.X, w.Z, [[F.zero()], [F.one()]])

    def doubled_representation():
        F = Field(4)
        w = Weyl(F, 2, F.zeta(2), F.zeta(1))
        dbl = lambda M: [[M[r % 2][c % 2] if (r < 2) == (c < 2) else F.zero() for c in range(4)]
                         for r in range(4)]
        intertwiner(w, dbl(w.X), dbl(w.Z), [[F.one()], [F.zero()], [F.zero()], [F.zero()]])

    def heisenberg_nonprime():
        heis_law(9, 1)

    def heisenberg_without_half():
        heis_law(3, 1, half=False)

    def clifford_scaled_h():
        clifford_to_symplectic(mscale(Z8, Z8.rat(2), hadamard()))

    def clifford_t_gate():
        clifford_to_symplectic([[Z8.one(), Z8.zero()], [Z8.zero(), Z8.zeta(1)]])

    def not_symplectic():
        symplectic(1, [1, 1, 0, 0])

    def not_cocycle():
        F = Field(4)
        bad = [[F.one()] * 4 for _ in range(4)]
        bad[1][2] = F.rat(-1)
        twisted_algebra(F, square_group(2), bad)

    def not_normalised():
        F = Field(4)
        bad = [[F.one()] * 4 for _ in range(4)]
        bad[0][1] = F.rat(-1)
        twisted_algebra(F, square_group(2), bad)

    def nonabelian():
        F = Field(4)
        perms = [(0, 1, 2), (0, 2, 1), (1, 0, 2), (1, 2, 0), (2, 0, 1), (2, 1, 0)]
        s3 = [[perms.index(tuple(a[b[i]] for i in range(3))) for b in perms] for a in perms]
        twisted_algebra(F, s3, [[F.one()] * 6 for _ in range(6)])

    def non_hermitian_state():
        F, w, ops = _gross5()
        rho = mzero(F, 5, 5)
        rho[0][1] = F.one()
        wigner_rho(w, rho, ops)

    def irrational_projection():
        F, w, ops = _gross5()
        rational_table(F, wigner_rho(w, _magic5(F), ops))

    def char_p_size_one():
        char_p_model(1)

    return [
        ("refuse:nonprimitive_root", nonprimitive_root),
        ("refuse:even_d_without_2d_root", even_without_tau),
        ("refuse:intertwiner_rescaled_seed", rescaled_seed),
        ("refuse:intertwiner_wrong_eigenvector", wrong_eigenvector),
        ("refuse:intertwiner_clock_as_shift", clock_as_shift),
        ("refuse:intertwiner_identity_as_seed", identity_as_seed),
        ("refuse:intertwiner_wrong_period_minus_x", wrong_period),
        ("refuse:intertwiner_wrong_eigenvalue_d2", wrong_eigenvalue_d2),
        ("refuse:intertwiner_doubled_representation", doubled_representation),
        ("refuse:heisenberg_nonprime_modulus", heisenberg_nonprime),
        ("refuse:heisenberg_cocycle_without_half", heisenberg_without_half),
        ("refuse:clifford_scaled_hadamard", clifford_scaled_h),
        ("refuse:clifford_t_gate", clifford_t_gate),
        ("refuse:not_symplectic", not_symplectic),
        ("refuse:twisted_not_cocycle", not_cocycle),
        ("refuse:twisted_not_normalised", not_normalised),
        ("refuse:twisted_nonabelian", nonabelian),
        ("refuse:wigner_non_hermitian_state", non_hermitian_state),
        ("refuse:wigner_irrational_projection", irrational_projection),
        ("refuse:char_p_size_one", char_p_size_one),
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
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
