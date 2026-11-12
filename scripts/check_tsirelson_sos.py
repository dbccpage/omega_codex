#!/usr/bin/env python3
"""Exact checks for the Tsirelson bound by an operator sum of squares: the rational
`Q(i)` instance, the `Q(zeta_8)` certificate, the norm-admission controls, the deficit of
the rational value and the conductor of `sqrt 2`. Every figure is FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; no legacy data file
is loaded and nothing is copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120,
  code/rust/core_quantum_physics/src/composition_quantum_bound.rs and
  code/rust/tests/core_quantum_physics/composition_quantum_bound.rs: the instance
  A = Z, X and B = (3Z +- 4X)/5 on Phi+ (CHSH 14/5, s^2 = 196/25, variance slack plus
  operator slack 4/25; the split computed here is variance 0, operator 4/25), the PR box refused by s^2 <= 8, the non-involution 2X refused.
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795, code/python/src/qm/page_wootters.py
  (QM-218 part (b)): Q(zeta_8) with s2 = z - z^3, the Landau identity and the SOS
  4I - s2 B = W1^dagger W1 + W2^dagger W2.
- TFQM 127b1519..., code/python/tests/test_chsh_norm_admission.py and
  dag/derivations/10_finite_qm_core/tfq_2621_chsh_norm_admission_comparison.md: l1 and
  l-infinity witnesses reach 4, the l2 witness reaches 2 sqrt 2 over Q(sqrt 2), the
  parallelogram defect, the signed PR global section refused as a joint law.
- TFQM 127b1519..., code/rust/src/qm/campaigns/quantum_correlation.rs: the deficit
  2 sqrt 2 - 14/5 has minimal polynomial 25x^2 + 140x - 4; attaining 2 sqrt 2 needs sqrt 2,
  which lies in Q(zeta_n) iff 8 | n.

Operator certificate. For Hermitian involutions with commuting legs, with
p = A0 A1 B0 B1 and q = A0 A1 B1 B0, the identity
8I - S^2 = (I + p)^dagger (I + p) + (I - q)^dagger (I - q) holds (it uses neither i nor 1/2);
it is checked here on every operator instance, and the Lean module
lean4/WitnessedDifference/TsirelsonOperatorSOS.lean carries it in any ring with a star map (additive,
product-reversing, unital).

Conductor. For each n in 1..N_MAX the script returns a certificate, re-checked exactly:
if 8 | n, the element zeta^(n/8) - zeta^(3n/8) squares to 2 modulo the cyclotomic
polynomial Phi_n; otherwise a prime p = 1 (mod n) with p = +-3 (mod 8). The negative
certificate rests on a cited fact that is not re-derived here: a prime p = 1 (mod n)
splits completely in Q(zeta_n), so if sqrt 2 were in Q(zeta_n) then 2 would be a square
mod p, while p = +-3 (mod 8) makes 2 a non-square (the second supplement of quadratic
reciprocity, checked here by Euler's criterion). The general statement for all n is the
cited theorem; only the range 1..N_MAX is computed.

Not checked: real or complex states, the operator order S^2 <= 8 on general matrices,
any claim beyond these finite instances. Floats and bools are refused.

Usage: python3 scripts/check_tsirelson_sos.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import product
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_CB_PATH = ROOT / "scripts/check_cycle_balance_phi1.py"
_spec = importlib.util.spec_from_file_location("_cycle_balance_phi1_for_tsirelson", _CB_PATH)
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)
mat_mul = _cb.mat_mul      # generic exact matrix product, reused
mat_vec = _cb.mat_vec
dot = _cb.dot

N_MAX = 48


class Refusal(Exception):
    """An input or a certificate was rejected."""


def rational(x):
    if type(x) is int or type(x) is Fraction:
        return Fraction(x)
    raise Refusal(f"entry {x!r} is not an exact int or Fraction")


# ---------------------------------------------------------------- exact scalars
class QI:
    """Gaussian rational a + b i."""
    __slots__ = ("re", "im")

    def __init__(self, re=0, im=0):
        self.re, self.im = rational(re), rational(im)

    @staticmethod
    def of(x):
        return x if isinstance(x, QI) else QI(rational(x))

    def __add__(self, o):
        o = QI.of(o)
        return QI(self.re + o.re, self.im + o.im)

    __radd__ = __add__

    def __neg__(self):
        return QI(-self.re, -self.im)

    def __sub__(self, o):
        return self + (-QI.of(o))

    def __mul__(self, o):
        o = QI.of(o)
        return QI(self.re * o.re - self.im * o.im, self.re * o.im + self.im * o.re)

    __rmul__ = __mul__

    def conj(self):
        return QI(self.re, -self.im)

    def __eq__(self, o):
        try:
            o = QI.of(o)
        except Refusal:
            return False
        return self.re == o.re and self.im == o.im

    def __hash__(self):
        return hash((self.re, self.im))

    def __repr__(self):
        return f"{self.re}+{self.im}i"


class Z8:
    """c0 + c1 z + c2 z^2 + c3 z^3 in Q(zeta_8), z^4 = -1."""
    __slots__ = ("c",)

    def __init__(self, c0=0, c1=0, c2=0, c3=0):
        self.c = tuple(rational(x) for x in (c0, c1, c2, c3))

    @staticmethod
    def of(x):
        return x if isinstance(x, Z8) else Z8(rational(x))

    def __add__(self, o):
        o = Z8.of(o)
        return Z8(*(a + b for a, b in zip(self.c, o.c)))

    __radd__ = __add__

    def __neg__(self):
        return Z8(*(-a for a in self.c))

    def __sub__(self, o):
        return self + (-Z8.of(o))

    def __mul__(self, o):
        o = Z8.of(o)
        out = [Fraction(0)] * 4
        for i, a in enumerate(self.c):
            for j, b in enumerate(o.c):
                k = i + j
                if k < 4:
                    out[k] += a * b
                else:
                    out[k - 4] -= a * b
        return Z8(*out)

    __rmul__ = __mul__

    def conj(self):
        c0, c1, c2, c3 = self.c
        return Z8(c0, -c3, -c2, -c1)

    def __eq__(self, o):
        try:
            o = Z8.of(o)
        except Refusal:
            return False
        return self.c == o.c

    def __hash__(self):
        return hash(self.c)

    def __repr__(self):
        return "Z8" + repr(tuple(str(x) for x in self.c))


S2 = Z8(0, 1, 0, -1)                       # z - z^3
INV_S2 = Z8(0, Fraction(1, 2), 0, Fraction(-1, 2))


class QS2:
    """a + b sqrt 2, ordered at the positive real embedding."""
    __slots__ = ("a", "b")

    def __init__(self, a=0, b=0):
        self.a, self.b = rational(a), rational(b)

    @staticmethod
    def of(x):
        return x if isinstance(x, QS2) else QS2(rational(x))

    def __add__(self, o):
        o = QS2.of(o)
        return QS2(self.a + o.a, self.b + o.b)

    __radd__ = __add__

    def __neg__(self):
        return QS2(-self.a, -self.b)

    def __sub__(self, o):
        return self + (-QS2.of(o))

    def __rsub__(self, o):
        return QS2.of(o) - self

    def __mul__(self, o):
        o = QS2.of(o)
        return QS2(self.a * o.a + 2 * self.b * o.b, self.a * o.b + self.b * o.a)

    __rmul__ = __mul__

    def sign(self):
        a, b = self.a, self.b
        if b == 0:
            return (a > 0) - (a < 0)
        if a == 0:
            return (b > 0) - (b < 0)
        if a > 0 and b > 0:
            return 1
        if a < 0 and b < 0:
            return -1
        d = a * a - 2 * b * b          # nonzero for rational a, b with b != 0
        return ((d > 0) - (d < 0)) * (1 if a > 0 else -1)

    def __abs__(self):
        return -self if self.sign() < 0 else self

    def __eq__(self, o):
        try:
            o = QS2.of(o)
        except Refusal:
            return False
        return self.a == o.a and self.b == o.b

    def __hash__(self):
        return hash((self.a, self.b))

    def __repr__(self):
        return f"{self.a}+{self.b}r2"


ROOT2 = QS2(0, 1)


# ---------------------------------------------------------------- matrices
def check_matrix(M, name, cls):
    if not isinstance(M, (list, tuple)) or not M:
        raise Refusal(f"{name}: not a nonempty matrix")
    n = len(M)
    out = []
    for row in M:
        if not isinstance(row, (list, tuple)) or len(row) != n:
            raise Refusal(f"{name}: not square")
        out.append([cls.of(x) for x in row])
    return out


def eye(n, cls):
    return [[cls.of(1 if i == j else 0) for j in range(n)] for i in range(n)]


def madd(A, B):
    return [[a + b for a, b in zip(r, s)] for r, s in zip(A, B)]


def msub(A, B):
    return [[a - b for a, b in zip(r, s)] for r, s in zip(A, B)]


def scale(c, A):
    return [[c * a for a in r] for r in A]


def dagger(A):
    return [[A[j][i].conj() for j in range(len(A))] for i in range(len(A))]


def kron(A, B):
    nb = len(B)
    return [[A[i // nb][j // nb] * B[i % nb][j % nb] for j in range(len(A) * nb)]
            for i in range(len(A) * nb)]


def comm(A, B):
    return msub(mat_mul(A, B), mat_mul(B, A))


def trace(A):
    return sum((A[i][i] for i in range(len(A))), type(A[0][0]).of(0))


def chsh_operator(a0, a1, b0, b1):
    return madd(mat_mul(a0, madd(b0, b1)), mat_mul(a1, msub(b0, b1)))


def certify_operator_model(alice, bob, cls):
    """Refuse unless the settings are Hermitian involutions with commuting legs; return
    S, S^2 and the checked Landau identity and sum-of-squares certificate."""
    a0, a1 = (check_matrix(m, f"A{k}", cls) for k, m in enumerate(alice))
    b0, b1 = (check_matrix(m, f"B{k}", cls) for k, m in enumerate(bob))
    n = len(a0)
    if any(len(m) != n for m in (a1, b0, b1)):
        raise Refusal("settings have different dimensions")
    I = eye(n, cls)
    for name, m in (("A0", a0), ("A1", a1), ("B0", b0), ("B1", b1)):
        if mat_mul(m, m) != I:
            raise Refusal(f"{name} is not an involution")
        if dagger(m) != m:
            raise Refusal(f"{name} is not Hermitian")
    for x in (a0, a1):
        for y in (b0, b1):
            if mat_mul(x, y) != mat_mul(y, x):
                raise Refusal("an Alice setting does not commute with a Bob setting")
    S = chsh_operator(a0, a1, b0, b1)
    S2m = mat_mul(S, S)
    if S2m != msub(scale(cls.of(4), I), mat_mul(comm(a0, a1), comm(b0, b1))):
        raise Refusal("Landau identity failed")
    p = mat_mul(mat_mul(a0, a1), mat_mul(b0, b1))
    q = mat_mul(mat_mul(a0, a1), mat_mul(b1, b0))
    verify_sos_certificate(S2m, madd(I, p), msub(I, q), cls)
    return S, S2m


def verify_sos_certificate(S2m, U, V, cls):
    """8I - S^2 = U^dagger U + V^dagger V, exactly."""
    n = len(S2m)
    lhs = msub(scale(cls.of(8), eye(n, cls)), S2m)
    rhs = madd(mat_mul(dagger(U), U), mat_mul(dagger(V), V))
    if lhs != rhs:
        raise Refusal("sum-of-squares certificate for 8I - S^2 failed")
    return True


def require_squared_chsh_bound(value):
    """Necessary condition for an operator model: CHSH^2 <= 8."""
    v = rational(value)
    if v * v > 8:
        raise Refusal(f"CHSH value {v} has square {v * v} > 8")
    return v


# ---------------------------------------------------------------- fixtures
Z2 = [[1, 0], [0, -1]]
X2 = [[0, 1], [1, 0]]
I2 = [[1, 0], [0, 1]]


def _q(M, cls):
    return [[cls.of(x) for x in r] for r in M]


def rational_instance(alice1=None):
    """The PFP Q(i) instance; `alice1` replaces A1 (for the refusal control)."""
    z, x, i2 = _q(Z2, QI), _q(X2, QI), _q(I2, QI)
    a1 = alice1 if alice1 is not None else x
    alice = [kron(z, i2), kron(a1, i2)]
    b0 = madd(scale(QI(Fraction(3, 5)), z), scale(QI(Fraction(4, 5)), x))
    b1 = msub(scale(QI(Fraction(3, 5)), z), scale(QI(Fraction(4, 5)), x))
    bob = [kron(i2, b0), kron(i2, b1)]
    S, S2m = certify_operator_model(alice, bob, QI)
    phi = [QI(1), QI(0), QI(0), QI(1)]
    rho = scale(QI(Fraction(1, 2)), [[u * v.conj() for v in phi] for u in phi])
    s = trace(mat_mul(rho, S))
    s2 = trace(mat_mul(rho, S2m))
    if s.im != 0 or s2.im != 0:
        raise Refusal("expectation of a Hermitian operator is not real")
    s, s2 = s.re, s2.re
    variance, operator = s2 - s * s, 8 - s2
    if variance < 0 or operator < 0:
        raise Refusal("negative slack")
    return {"chsh": s, "chsh_sq": s * s, "second_moment": s2, "variance_slack": variance,
            "operator_slack": operator}


def case_rational_instance():
    r = rational_instance()
    assert r["chsh"] == Fraction(14, 5) and r["chsh_sq"] == Fraction(196, 25)
    assert r["variance_slack"] + r["operator_slack"] == Fraction(4, 25)
    assert r["variance_slack"] == 0 and r["operator_slack"] == Fraction(4, 25)
    assert r["chsh"] > 2
    require_squared_chsh_bound(r["chsh"])
    return {k: str(v) for k, v in r.items()}


def zeta8_instance():
    z, x, i2 = _q(Z2, Z8), _q(X2, Z8), _q(I2, Z8)
    a0, a1 = kron(z, i2), kron(x, i2)
    b0 = kron(i2, scale(INV_S2, madd(z, x)))
    b1 = kron(i2, scale(INV_S2, msub(z, x)))
    return a0, a1, b0, b1


def case_zeta8_certificate():
    assert S2 * S2 == Z8(2) and S2.conj() == S2 and S2 * INV_S2 == Z8(1)
    a0, a1, b0, b1 = zeta8_instance()
    B, B2 = certify_operator_model([a0, a1], [b0, b1], Z8)
    I = eye(4, Z8)
    w1 = msub(scale(INV_S2, madd(a0, a1)), b0)
    w2 = msub(scale(INV_S2, msub(a0, a1)), b1)
    sos = madd(mat_mul(dagger(w1), w1), mat_mul(dagger(w2), w2))
    if sos != msub(scale(Z8(4), I), scale(S2, B)):
        raise Refusal("4I - s2 B = W1^dagger W1 + W2^dagger W2 failed")
    if msub(scale(Z8(2) * S2, I), B) != scale(INV_S2, sos):
        raise Refusal("2 s2 I - B = s2^-1 (W1^dagger W1 + W2^dagger W2) failed")
    phi = [Z8(1), Z8(0), Z8(0), Z8(1)]
    assert mat_vec(B, phi) == [Z8(2) * S2 * c for c in phi]
    assert all(c == Z8(0) for c in mat_vec(w1, phi) + mat_vec(w2, phi))
    ket00 = [Z8(1), Z8(0), Z8(0), Z8(0)]
    assert sum((u.conj() * v for u, v in zip(ket00, mat_vec(B, ket00))), Z8(0)) == S2
    return {"bell_eigenvalue": "2 s2", "product_state_value": "s2", "certificates": 3}


DUAL = {"l1": "linf", "l2": "l2", "linf": "l1"}


def norm_sq(v, norm):
    u, w = (QS2.of(c) for c in v)
    if norm == "l2":
        return u * u + w * w
    if norm == "l1":
        t = abs(u) + abs(w)
    elif norm == "linf":
        t = abs(u) if (abs(u) - abs(w)).sign() >= 0 else abs(w)
    else:
        raise Refusal("norm must be l1, l2 or linf")
    return t * t


def parallelogram_defect(u, v, norm):
    plus = [QS2.of(a) + QS2.of(b) for a, b in zip(u, v)]
    minus = [QS2.of(a) - QS2.of(b) for a, b in zip(u, v)]
    return norm_sq(plus, norm) + norm_sq(minus, norm) - 2 * (norm_sq(u, norm) + norm_sq(v, norm))


def norm_witness(norm, states, effects):
    """CHSH of states in the unit ball of `norm` read by effects in the dual unit ball."""
    if norm not in DUAL:
        raise Refusal("norm must be l1, l2 or linf")
    for v in states:
        if (norm_sq(v, norm) - 1).sign() > 0:
            raise Refusal(f"state outside the {norm} unit ball")
    for f in effects:
        if (norm_sq(f, DUAL[norm]) - 1).sign() > 0:
            raise Refusal(f"effect outside the {DUAL[norm]} unit ball")
    E = [[dot([QS2.of(c) for c in f], [QS2.of(c) for c in v]) for v in states] for f in effects]
    return E[0][0] + E[0][1] + E[1][0] - E[1][1]


def case_norm_admission():
    half = QS2(0, Fraction(1, 2))
    l1 = norm_witness("l1", ((1, 0), (0, 1)), ((1, 1), (1, -1)))
    linf = norm_witness("linf", ((1, 1), (1, -1)), ((1, 0), (0, 1)))
    l2 = norm_witness("l2", ((1, 0), (0, 1)), ((half, half), (half, -half)))
    assert l1 == 4 and linf == 4 and l2 == 2 * ROOT2 and l2 * l2 == 8
    defects = {n: parallelogram_defect((1, 0), (0, 1), n) for n in ("l1", "linf", "l2")}
    assert defects == {"l1": QS2(4), "linf": QS2(-2), "l2": QS2(0)}
    assert parallelogram_defect((Fraction(3, 5), Fraction(4, 5)), (ROOT2, -1), "l2") == 0
    return {"l1": str(l1), "linf": str(linf), "l2": str(l2),
            "basis_defects": {k: str(v) for k, v in defects.items()}}


def local_mixture_chsh(weights):
    w = [rational(x) for x in weights]
    if len(w) != 16 or any(x < 0 for x in w) or sum(w) != 1:
        raise Refusal("16 nonnegative normalized joint weights are required")
    total = Fraction(0)
    for weight, (a0, a1, b0, b1) in zip(w, product((-1, 1), repeat=4)):
        total += weight * (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1)
    return total


def case_classical_vertices():
    values = [a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1 for a0, a1, b0, b1 in product((-1, 1), repeat=4)]
    assert values.count(2) == 8 and values.count(-2) == 8
    mix = local_mixture_chsh([Fraction(i, 136) for i in range(1, 17)])
    assert abs(mix) <= 2
    return {"vertex_values": sorted(set(values)), "positive_mixture": str(mix)}


def is_square(n):
    return n >= 0 and isqrt(n) ** 2 == n


def case_deficit_polynomial():
    x = 2 * ROOT2 - Fraction(14, 5)
    assert x.sign() > 0, "14/5 < 2 sqrt 2"
    assert 25 * x * x + 140 * x - 4 == 0
    disc = 140 * 140 + 4 * 25 * 4
    assert disc == 20000 and not is_square(disc), "25x^2 + 140x - 4 is irreducible over Q"
    assert x.b != 0, "x is not rational, so the quadratic is its minimal polynomial"
    return {"deficit": str(x), "minimal_polynomial": "25*x^2 + 140*x - 4", "discriminant": disc}


# ---------------------------------------------------------------- conductor
def poly_mod(a, m):
    """Remainder of integer polynomial a by monic m (coefficient lists, low degree first)."""
    a = list(a)
    while len(a) >= len(m):
        c = a[-1]
        if c:
            shift = len(a) - len(m)
            for i, mc in enumerate(m):
                a[shift + i] -= c * mc
        a.pop()
    while a and a[-1] == 0:
        a.pop()
    return a


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1) if a and b else []
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return out


def poly_div_exact(a, m):
    a = list(a)
    q = [0] * (len(a) - len(m) + 1)
    for k in range(len(q) - 1, -1, -1):
        c = a[k + len(m) - 1]
        q[k] = c
        for i, mc in enumerate(m):
            a[k + i] -= c * mc
    if any(a):
        raise Refusal("inexact cyclotomic division")
    return q


def cyclotomic(n, _cache={}):
    if n not in _cache:
        p = [-1] + [0] * (n - 1) + [1]           # x^n - 1
        for d in range(1, n):
            if n % d == 0:
                p = poly_div_exact(p, cyclotomic(d))
        _cache[n] = p
    return _cache[n]


def is_prime(p):
    return p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def sqrt2_certificate(n):
    if type(n) is not int or n < 1:
        raise Refusal("n must be a positive int")
    if n % 8 == 0:
        k = n // 8
        elt = [0] * (3 * k + 1)
        elt[k], elt[3 * k] = 1, -1
        return ("member", elt)
    p = n + 1
    while not (is_prime(p) and p % n == 1 % n and p % 8 in (3, 5)):
        p += n
    return ("nonmember", p)


def verify_sqrt2_certificate(n, cert):
    kind, data = cert
    if kind == "member":
        if type(data) is not list or any(type(c) is not int for c in data):
            raise Refusal("member certificate must be an integer polynomial")
        if poly_mod(poly_mul(data, data), cyclotomic(n)) != [2]:
            raise Refusal(f"certificate does not square to 2 modulo Phi_{n}")
        return True
    if kind == "nonmember":
        p = data
        if type(p) is not int or not is_prime(p) or p % n != 1 % n:
            raise Refusal("nonmember certificate must be a prime p = 1 mod n")
        if pow(2, (p - 1) // 2, p) != p - 1:          # Euler: 2 is a non-square mod p
            raise Refusal(f"2 is a square mod {p}")
        return True
    raise Refusal("unknown certificate kind")


def case_conductor_eight():
    members = []
    for n in range(1, N_MAX + 1):
        cert = sqrt2_certificate(n)
        verify_sqrt2_certificate(n, cert)
        if (cert[0] == "member") != (n % 8 == 0):
            raise Refusal(f"wrong verdict at n = {n}")
        if cert[0] == "member":
            members.append(n)
    return {"range": [1, N_MAX], "members": members}


def case_zeta8_carries_sqrt2():
    # s2 = z - z^3 is the n = 8 member certificate
    assert sqrt2_certificate(8) == ("member", [0, 1, 0, -1])
    return {"s2": "z - z^3"}


# ---------------------------------------------------------------- refusals
def refuse_pr_box():
    pr = (1, 1, 1, -1)
    value = pr[0] + pr[1] + pr[2] - pr[3]
    assert value == 4
    require_squared_chsh_bound(value)


def refuse_pr_signed_section():
    weights = [Fraction(1 + (a0 * b0 + a0 * b1 + a1 * b0 - a1 * b1), 16)
               for a0, a1, b0, b1 in product((-1, 1), repeat=4)]
    assert sum(weights) == 1 and weights.count(Fraction(-1, 16)) == 8
    local_mixture_chsh(weights)


def refuse_non_involution():
    rational_instance(alice1=scale(QI(2), _q(X2, QI)))


def refuse_noncommuting_legs():
    z, x, i2 = _q(Z2, QI), _q(X2, QI), _q(I2, QI)
    certify_operator_model([kron(z, i2), kron(x, i2)], [kron(x, i2), kron(i2, z)], QI)


def refuse_non_hermitian():
    j = [[QI(1), QI(1)], [QI(0), QI(-1)]]            # an involution that is not Hermitian
    z, x, i2 = _q(Z2, QI), _q(X2, QI), _q(I2, QI)
    certify_operator_model([kron(j, i2), kron(x, i2)], [kron(i2, z), kron(i2, x)], QI)


def refuse_l2_with_l1_effects():
    norm_witness("l2", ((1, 0), (0, 1)), ((1, 1), (1, -1)))


def refuse_forged_certificate():
    z, x, i2 = _q(Z2, QI), _q(X2, QI), _q(I2, QI)
    a0, a1, b0, b1 = kron(z, i2), kron(x, i2), kron(i2, z), kron(i2, x)
    S = chsh_operator(a0, a1, b0, b1)
    I = eye(4, QI)
    q = mat_mul(mat_mul(a0, a1), mat_mul(b1, b0))
    p = mat_mul(mat_mul(a0, a1), mat_mul(b0, b1))
    verify_sos_certificate(mat_mul(S, S), madd(I, p), madd(I, q), QI)   # sign of q flipped


def refuse_forged_conductor():
    verify_sqrt2_certificate(12, ("member", [0, 1, 0, -1]))


def refuse_float_input():
    rational_instance(alice1=[[QI(0.0), QI(1)], [QI(1), QI(0)]])


def refuse_wrong_nonmember_prime():
    verify_sqrt2_certificate(8, ("nonmember", 17))


VALID = [
    ("valid:rational_qi_instance_14_5", case_rational_instance),
    ("valid:zeta8_sos_certificate", case_zeta8_certificate),
    ("valid:norm_admission_witnesses", case_norm_admission),
    ("valid:classical_vertices_and_mixture", case_classical_vertices),
    ("valid:deficit_minimal_polynomial", case_deficit_polynomial),
    ("valid:conductor_eight_1_to_48", case_conductor_eight),
    ("valid:zeta8_element_is_conductor_certificate", case_zeta8_carries_sqrt2),
]

REFUSALS = [
    ("refusal:pr_box_squared_bound", refuse_pr_box),
    ("refusal:pr_signed_global_section", refuse_pr_signed_section),
    ("refusal:non_involution_2X", refuse_non_involution),
    ("refusal:noncommuting_legs", refuse_noncommuting_legs),
    ("refusal:non_hermitian_involution", refuse_non_hermitian),
    ("refusal:l2_with_l1_dual_effects", refuse_l2_with_l1_effects),
    ("refusal:forged_sos_certificate", refuse_forged_certificate),
    ("refusal:forged_conductor_12", refuse_forged_conductor),
    ("refusal:nonmember_prime_at_8", refuse_wrong_nonmember_prime),
    ("refusal:float_entry", refuse_float_input),
]


def run_cases():
    out = []
    for name, fn in VALID:
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, fn in REFUSALS:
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
