#!/usr/bin/env python3
"""Exact check of odd-prime MUBs, Gauss and Weil sums, MUB tomography inversion, the
pseudo-density identity, the frame potential and square roots in cyclotomic fields.
Every figure is FINITE_COMPUTATION.

Sources (read-only references, statements reconstructed; no legacy data file is loaded):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  checks/independent/mub-prime-power-construction-odd.py (q in {3,5,7,9,11,13,25,27},
  psi(t) = zeta_p^Tr(t), Z[zeta_p] modulo the p-th cyclotomic polynomial),
  dag/derivations/independent/mub-prime-power-construction-odd.md (the odd-characteristic
  theorem and its two lemmas), dag/derivations/25_mub/tfq_0404_mub_tomography_inversion.md,
  code/rust/src/qm/campaigns/mub_reports.rs (the 1024-valuation census, replaced here by
  the trace identity), code/rust/tests/mub/test_frame_potential_verifier.rs
  (ideal frame potential k(d+k-1), Welch t = 2 bound).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_number_theory/src/character_sums.rs (verify_character_sum_identities),
  code/rust/core_number_theory/src/cyclotomic_field.rs (gauss_sum, sqrt_of_integer,
  quadratic_field_conductor, first_missing_quadratic_prime),
  code/rust/core_quantum_physics/src/mub/odd_prime.rs (chirp bases with 2^-1 s j^2 + k j),
  code/rust/core_quantum_physics/src/tomography.rs (rho = sum p Pi - I).

Carrier. Q(zeta_n) as coefficient vectors of length phi(n) modulo the n-th cyclotomic
polynomial (computed here by exact polynomial division), so equal elements have equal
vectors. Coefficients are Python ints or fractions.Fraction; floats and bools are
refused. GF(p^k) is built from the first monic irreducible polynomial of degree k
(irreducibility tested by trial division by every monic polynomial of degree <= k/2).

Checks (valid controls):
- gauss: g_p = sum_x zeta_p^(x^2) has g_p^2 = (-1)^((p-1)/2) p and |g_p|^2 = p,
  p in {3, 5, 7, 11, 13}.
- weil_q: over GF(q), psi(t) = zeta_p^Tr(t) is nontrivial and unitary, the trace has
  uniform fibres of size q/p, every linear sum sum_x psi(c x) is q [c = 0], and every
  quadratic sum G(a, b) = sum_x psi(a x^2 + b x), a != 0, has G conj(G) = q.
  q in {3, 5, 7} by default; 9, 25, 27 with --slow.
- chirp_mubs_d: the standard basis and the d chirp bases zeta_d^(2^-1 s j^2 + k j)
  (the PFP form) for d in {3, 5, 7}: pairings q [b = b'] inside a basis and
  q |<u, v>|^2 = |u|^2 |v|^2 across bases, d + 1 bases; the same set of vectors as the
  TFQM form psi(a x^2 + b x). With --slow also q = 9 over GF(9).
- lean_d3_table: the twelve vectors of lean4/WitnessedDifference/OddPrimeMubs.lean
  (`qvec`, omega^(a x^2 + k x)) in Q(zeta_3) = Eisenstein pairs; the norm through the
  reused `enorm` of scripts/check_relative_phase_witness.py agrees with u conj(u), and
  3 |<u,v>|^2 / (|u|^2 |v|^2) is the table `gram3` of the Lean module.
- tomography_d: for d in {2, 3, 5}, the complete sets above (d = 2: Z, X, Y over Z[i]),
  several trace-one Hermitian matrices rho (pure, mixed, with cyclotomic coherences):
  p_bj = tr(rho P_bj) is real (rational for d = 2, 3; in Q(sqrt 5) for d = 5) and sums to
  1 in every basis and A = sum p_bj P_bj - I equals rho
  entry by entry. For d = 2, 3 also the rank of the traceless projectors P_bj - I/d,
  computed over Q with `rank_exact` of scripts/check_cycle_balance_phi1.py on their
  rational coordinates, is d^2 - 1 (for Q(i) and Q(zeta_3) the rational coordinates are
  real coordinates, so this is the spanning step of the inversion proof).
- pseudo_density_d: rho = sum_b P_{b, j_b} - I has tr rho = 1 and tr rho^2 = d, for all
  d^(d+1) choices at d = 2, 3 and 24 fixed choices at d = 5, computed from the matrices.
  Since tr rho^2 = d > 1, rho is not positive semidefinite (a trace-one positive
  semidefinite matrix has tr rho^2 <= 1). This replaces the 1024-valuation census.
- frame_potential_d: FP = sum_{u,v} |<u,v>|^4 over the k d normalised vectors of the first
  k bases equals k (d + k - 1) for k = 1..d+1, d in {2, 3, 5}; FP >= the Welch value
  2 (k d)^2 / (d (d + 1)), with equality at k = d + 1; a non-unbiased pair of real bases
  (the standard basis and (3/5, 4/5), (-4/5, 3/5)) has FP = 6 + 98/625 > 6.
- sqrt_conductor: for squarefree f, sqrt(f) built from Gauss sums (and zeta_8 + zeta_8^-1
  for 2) and a power of i lies in Q(zeta_n) and squares to f, for n the conductor of
  Q(sqrt f) (|f| if f = 1 mod 4, else 4 |f|) and for 2n; the least prime whose conductor
  does not divide 120 is 7. Only this constructive direction is checked; that no square
  root exists when the conductor does not divide n is NOT checked.

Refusals: characteristic two (verify_weil on GF(2) refuses: |G(1, 0)|^2 = 0 != 2), the
ring Z/9 used as if it were a field (unbiasedness fails), a reducible modulus for GF(9)
(x^2 + 2 = (x - 1)(x + 1) over GF(3)) refused by the irreducibility guard, the same modulus
forced past that guard (refused by the trace-in-GF(3) guard) and, with both guards off, the
Weil identity itself failing (|G|^2 = 27 != 9); an incomplete family (one basis dropped) and
a matrix of trace two in the inversion, each refused once by its input guard and once,
with the guards off, by the comparison A != rho; a forged Gram entry; a float entry; and the Gauss-sum construction of sqrt(7) in
Q(zeta_7) (g_7^2 = -7, and the factor i it needs is not in Q(zeta_7); this refuses the
construction and is not a proof that no square root exists there).

Not checked: the odd-characteristic theorem for every field (prose in the derivation
note, OWED as core Lean); real or complex numbers beyond these exact fields; anything about
dimension 6; the 'only if' direction of the conductor criterion.

Usage: python3 scripts/check_odd_prime_mubs.py [--json] [--slow]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


# Eisenstein norm shared with check_relative_phase_witness.py; exact rank over Q shared
# with check_cycle_balance_phi1.py.
_rpw = _load("relative_phase_witness_for_odd_prime_mubs", "scripts/check_relative_phase_witness.py")
_cb = _load("cycle_balance_for_odd_prime_mubs", "scripts/check_cycle_balance_phi1.py")
enorm = _rpw.enorm
rank_exact = _cb.rank_exact


class Refusal(Exception):
    """An input or a claim was rejected."""


def _exact(x):
    if type(x) is bool or not isinstance(x, (int, Fraction)):
        raise Refusal(f"entry {x!r} is not an exact int or Fraction")
    return x


# ---------------------------------------------------------------- integer polynomials
def poly_divmod(a, b):
    """Exact division of integer polynomials (low degree first), b monic."""
    a = list(a)
    q = [0] * max(1, len(a) - len(b) + 1)
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1]
        if c:
            q[i] = c
            for j, bj in enumerate(b):
                a[i + j] -= c * bj
    return q, a[:len(b) - 1]


def poly_mul(a, b):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] += x * y
    return out


_PHI = {}


def cyclotomic_poly(n):
    """Phi_n with integer coefficients, low degree first."""
    if n not in _PHI:
        num = [-1] + [0] * (n - 1) + [1]
        den = [1]
        for d in range(1, n):
            if n % d == 0:
                den = poly_mul(den, cyclotomic_poly(d))
        q, r = poly_divmod(num, den)
        if any(r):
            raise AssertionError("x^n - 1 is not divisible by the lower cyclotomic factors")
        while len(q) > 1 and q[-1] == 0:
            q.pop()
        _PHI[n] = q
    return _PHI[n]


# ---------------------------------------------------------------- Q(zeta_n)
class Cyc:
    """Q(zeta_n): coefficient tuples of length phi(n), reduced modulo Phi_n."""

    def __init__(self, n):
        if type(n) is not int or n < 1:
            raise Refusal("conductor must be a positive int")
        self.n = n
        self.phi = cyclotomic_poly(n)
        self.deg = len(self.phi) - 1
        self._pow = [self.reduce([0] * k + [1]) for k in range(n)]

    def reduce(self, coeffs):
        c = list(coeffs) + [0] * max(0, self.deg - len(coeffs))
        for i in range(len(c) - 1, self.deg - 1, -1):
            x = c[i]
            if x:
                for j, pj in enumerate(self.phi):
                    c[i - self.deg + j] -= x * pj
        return tuple(c[:self.deg])

    def of(self, x):
        return self.reduce([_exact(x)])

    def zeta(self, k):
        return self._pow[k % self.n]

    def add(self, a, b):
        return tuple(x + y for x, y in zip(a, b))

    def sub(self, a, b):
        return tuple(x - y for x, y in zip(a, b))

    def scale(self, c, a):
        _exact(c)
        return tuple(c * x for x in a)

    def mul(self, a, b):
        return self.reduce(poly_mul(list(a), list(b)))

    def conj(self, a):
        out = [0] * self.deg
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(self._pow[(-i) % self.n]):
                    out[j] += x * y
        return tuple(out)

    def zero(self):
        return (0,) * self.deg

    def norm2(self, a):
        """a conj(a), which is real (a rational in this carrier only when it is one)."""
        return self.mul(a, self.conj(a))

    def rational(self, a):
        """The rational value of a, or Refusal when a is not rational."""
        if any(x != 0 for x in a[1:]):
            raise Refusal(f"{a} is not rational")
        return a[0]


def ip(K, u, v):
    s = K.zero()
    for x, y in zip(u, v):
        s = K.add(s, K.mul(K.conj(x), y))
    return s


# ---------------------------------------------------------------- GF(p^k)
def _monic_polys(p, k):
    for tail in itertools.product(range(p), repeat=k):
        yield list(tail) + [1]


def _polymod_p(a, b, p):
    """Remainder of a by monic b over GF(p)."""
    a = [x % p for x in a]
    for i in range(len(a) - len(b), -1, -1):
        c = a[i + len(b) - 1]
        if c:
            for j, bj in enumerate(b):
                a[i + j] = (a[i + j] - c * bj) % p
    return a[:len(b) - 1]


def is_irreducible(p, f):
    """Monic f over GF(p) has no monic factor of degree 1..deg/2."""
    k = len(f) - 1
    for d in range(1, k // 2 + 1):
        for g in _monic_polys(p, d):
            if not any(_polymod_p(f, g, p)):
                return False
    return True


def _is_prime(n):
    return n >= 2 and all(n % d for d in range(2, int(n ** 0.5) + 1))


class GF:
    """GF(p^k) as tuples of length k over Z/p modulo a monic irreducible `modulus`."""

    def __init__(self, p, k, modulus=None, check=True, strict_trace=True):
        if type(p) is not int or type(k) is not int or k < 1:
            raise Refusal("p and k must be ints, k >= 1")
        if not _is_prime(p):
            raise Refusal(f"{p} is not prime: Z/{p} is not a field")
        self.p, self.k, self.q = p, k, p ** k
        if modulus is None:
            modulus = next(f for f in _monic_polys(p, k) if is_irreducible(p, f))
        if len(modulus) != k + 1 or modulus[-1] != 1:
            raise Refusal("modulus must be monic of degree k")
        if check and not is_irreducible(p, modulus):
            raise Refusal(f"modulus {modulus} is reducible over GF({p})")
        self.modulus = modulus
        self.strict_trace = strict_trace
        self.elems = [tuple(e) for e in itertools.product(range(p), repeat=k)]
        self.zero = (0,) * k
        self.one = (1,) + (0,) * (k - 1)

    def base(self, c):
        return ((c % self.p),) + (0,) * (self.k - 1)

    def add(self, a, b):
        return tuple((x + y) % self.p for x, y in zip(a, b))

    def neg(self, a):
        return tuple((-x) % self.p for x in a)

    def mul(self, a, b):
        return tuple(_polymod_p(poly_mul(list(a), list(b)) + [0] * self.k, self.modulus, self.p))

    def power(self, a, e):
        r = self.one
        for _ in range(e):
            r = self.mul(r, a)
        return r

    def trace(self, a):
        s, x = self.zero, a
        for _ in range(self.k):
            s = self.add(s, x)
            x = self.power(x, self.p)
        if any(s[1:]) and self.strict_trace:
            raise Refusal(f"trace of {a} is not in GF({self.p}): the modulus is not irreducible")
        return s[0]


def psi_table(F, K):
    """psi(t) = zeta_p^Tr(t), realised in K = Q(zeta_n) with p | n."""
    if K.n % F.p:
        raise Refusal(f"Q(zeta_{K.n}) does not contain the {F.p}-th roots of unity")
    return {t: K.zeta((K.n // F.p) * F.trace(t)) for t in F.elems}


# ---------------------------------------------------------------- Gauss and Weil sums
def gauss_sum(p, K=None):
    if not _is_prime(p) or p == 2:
        raise Refusal(f"{p} is not an odd prime")
    K = K or Cyc(p)
    if K.n % p:
        raise Refusal(f"Q(zeta_{K.n}) does not contain the {p}-th roots of unity")
    s = K.zero()
    for x in range(p):
        s = K.add(s, K.zeta((K.n // p) * (x * x % p)))
    return s


def check_gauss(p):
    K = Cyc(p)
    g = gauss_sum(p, K)
    sign = 1 if p % 4 == 1 else -1
    if K.mul(g, g) != K.of(sign * p):
        raise Refusal(f"g_{p}^2 != {sign * p}")
    if K.norm2(g) != K.of(p):
        raise Refusal(f"|g_{p}|^2 != {p}")
    return f"g_{p}^2 = {sign * p}, |g_{p}|^2 = {p}"


def verify_weil(F, quadratic_only=False):
    """All identities of the Weil-sum lemma over F, or Refusal. With `quadratic_only`, only
    the quadratic sums |G(a, b)|^2 = q are tested (used to show that the identity itself
    fails for a forced reducible modulus)."""
    K = Cyc(F.p)
    psi = psi_table(F, K)
    q = F.q
    one = K.of(1)
    if quadratic_only:
        for a in F.elems:
            if a == F.zero:
                continue
            for b in F.elems:
                s = K.zero()
                for x in F.elems:
                    s = K.add(s, psi[F.add(F.mul(a, F.mul(x, x)), F.mul(b, x))])
                if K.norm2(s) != K.of(q):
                    raise Refusal(f"|G({a},{b})|^2 = {K.rational(K.norm2(s))} != {q}")
        return {"q": q}
    if all(psi[t] == one for t in F.elems):
        raise Refusal("psi is trivial")
    for t in F.elems:
        if K.conj(psi[t]) != psi[F.neg(t)]:
            raise Refusal(f"psi not unitary at {t}")
    fibres = {}
    for t in F.elems:
        fibres[F.trace(t)] = fibres.get(F.trace(t), 0) + 1
    if sorted(fibres.values()) != [q // F.p] * F.p:
        raise Refusal(f"trace fibres {fibres} are not uniform")
    lin = 0
    for c in F.elems:
        s = K.zero()
        for x in F.elems:
            s = K.add(s, psi[F.mul(c, x)])
        if s != (K.of(q) if c == F.zero else K.zero()):
            raise Refusal(f"linear sum at c = {c} is {s}")
        lin += c != F.zero
    quad = 0
    for a in F.elems:
        if a == F.zero:
            continue
        for b in F.elems:
            s = K.zero()
            for x in F.elems:
                s = K.add(s, psi[F.add(F.mul(a, F.mul(x, x)), F.mul(b, x))])
            if K.norm2(s) != K.of(q):
                raise Refusal(f"|G({a},{b})|^2 = {K.norm2(s)} != {q}")
            quad += 1
    return {"q": q, "linear_sums_checked": lin, "gauss_sums_checked": quad}


# ---------------------------------------------------------------- bases
def std_basis(K, d):
    return [[K.of(1) if x == y else K.zero() for x in range(d)] for y in range(d)]


def chirp_bases_prime(d):
    """PFP form: zeta_d^(2^-1 s j^2 + k j), s, k in Z/d, plus the standard basis."""
    if d == 2 or not _is_prime(d):
        raise Refusal(f"{d} is not an odd prime")
    K = Cyc(d)
    inv2 = (d + 1) // 2
    bases = [std_basis(K, d)]
    for s in range(d):
        bases.append([[K.zeta(inv2 * s * j * j + k * j) for j in range(d)] for k in range(d)])
    return K, bases


def chirp_bases_ring(m):
    """The same formula over the ring Z/m with zeta_m, used only as a refusal for composite m."""
    K = Cyc(m)
    bases = [std_basis(K, m)]
    for s in range(m):
        bases.append([[K.zeta(s * j * j + k * j) for j in range(m)] for k in range(m)])
    return K, bases


def chirp_bases_field(F):
    """TFQM form over GF(q): psi(a x^2 + b x)."""
    K = Cyc(F.p)
    psi = psi_table(F, K)
    bases = [std_basis(K, F.q)]
    for a in F.elems:
        bases.append([[psi[F.add(F.mul(a, F.mul(x, x)), F.mul(b, x))] for x in F.elems]
                      for b in F.elems])
    return K, bases


def qubit_bases():
    """d = 2 over Q(zeta_4) = Q(i): Z, X, Y."""
    K = Cyc(4)
    one, i = K.of(1), K.zeta(1)
    neg = lambda a: K.scale(-1, a)
    return K, [std_basis(K, 2), [[one, one], [one, neg(one)]], [[one, i], [one, neg(i)]]]


def verify_mub_gram(K, bases):
    """Orthogonality inside, d |<u,v>|^2 = |u|^2 |v|^2 across; returns pairings checked."""
    d = len(bases[0])
    if len(bases) != d + 1 or any(len(B) != d for B in bases):
        raise Refusal(f"{len(bases)} bases of sizes {[len(B) for B in bases]}, not d + 1 = {d + 1}")
    norms = [K.rational(ip(K, B[0], B[0])) for B in bases]
    count = 0
    for b, B in enumerate(bases):
        for c, C in enumerate(bases):
            for j, u in enumerate(B):
                for k, v in enumerate(C):
                    g = ip(K, u, v)
                    if b == c:
                        want = K.of(norms[b]) if j == k else K.zero()
                        if g != want:
                            raise Refusal(f"basis {b}: <{j},{k}> = {g}")
                    elif K.scale(d, K.norm2(g)) != K.of(norms[b] * norms[c]):
                        raise Refusal(f"bases {b},{c}: d |<{j},{k}>|^2 = {K.scale(d, K.norm2(g))}")
                    count += 1
    return count


def check_chirp(d):
    K, bases = chirp_bases_prime(d)
    n = verify_mub_gram(K, bases)
    _, tf = chirp_bases_field(GF(d, 1))
    if sorted(map(tuple, sum(bases, []))) != sorted(map(tuple, sum(tf, []))):
        raise Refusal("PFP and TFQM chirp forms give different vector sets")
    return f"{d + 1} bases, {n} pairings; same vectors as psi(a x^2 + b x)"


# ---------------------------------------------------------------- the Lean d = 3 table
def lean_qvec(K):
    """`qvec` of OddPrimeMubs.lean: basis 0 standard, basis a+1: omega^(a x^2 + k x)."""
    vecs = {}
    for k in range(3):
        vecs[(0, k)] = [K.of(1) if x == k else K.zero() for x in range(3)]
    for a in range(3):
        for k in range(3):
            vecs[(a + 1, k)] = [K.zeta(a * x * x + k * x) for x in range(3)]
    return vecs


def gram3(b, j, c, k):
    return (3 if j == k else 0) if b == c else 1


def check_lean_d3_table(table=None):
    K = Cyc(3)
    vecs = lean_qvec(K)
    nrm = {b: 1 if b == 0 else 3 for b in range(4)}
    table = table or gram3
    for (b, j), u in vecs.items():
        for (c, k), v in vecs.items():
            g = ip(K, u, v)
            n2 = K.norm2(g)
            if n2 != (enorm(g), 0):
                raise Refusal(f"Eisenstein norm of {g}: {n2} against enorm {enorm(g)}")
            val = Fraction(3 * enorm(g), nrm[b] * nrm[c])
            if val != table(b, j, c, k):
                raise Refusal(f"3 tr(P_{b}{j} P_{c}{k}) = {val}, table says {table(b, j, c, k)}")
    return "144 pairings: 3 tr(P P) = gram3, norms agree with enorm"


# ---------------------------------------------------------------- matrices over Q(zeta_n)
def projector(K, v):
    n2 = K.rational(ip(K, v, v))
    return [[K.scale(Fraction(1, n2), K.mul(x, K.conj(y))) for y in v] for x in v]


def mat_add(K, A, B):
    return [[K.add(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def mat_scale(K, c, A):
    return [[K.mul(c, a) for a in r] for r in A]


def ident(K, d):
    return [[K.of(1) if i == j else K.zero() for j in range(d)] for i in range(d)]


def trace(K, A):
    s = K.zero()
    for i in range(len(A)):
        s = K.add(s, A[i][i])
    return s


def tr_prod(K, A, B):
    s = K.zero()
    for i in range(len(A)):
        for j in range(len(A)):
            s = K.add(s, K.mul(A[i][j], B[j][i]))
    return s


def is_hermitian(K, A):
    return all(A[i][j] == K.conj(A[j][i]) for i in range(len(A)) for j in range(len(A)))


def complete_set(d):
    if d == 2:
        return qubit_bases()
    return chirp_bases_prime(d)


def reconstruct(K, bases, rho, guards=True):
    """p_bj = tr(rho P_bj) and A = sum p_bj P_bj - I, checked against rho. With
    guards=False the trace-one, d + 1 bases and per-basis normalisation guards are skipped,
    so only the final comparison A = rho can refuse."""
    d = len(rho)
    for r in rho:
        for x in r:
            for c in x:
                _exact(c)
    if not is_hermitian(K, rho):
        raise Refusal("rho is not Hermitian")
    if guards and trace(K, rho) != K.of(1):
        raise Refusal("rho does not have trace one")
    if guards and len(bases) != d + 1:
        raise Refusal(f"{len(bases)} bases: the inversion needs d + 1 = {d + 1}")
    A = mat_scale(K, K.of(-1), ident(K, d))
    for B in bases:
        total = K.zero()
        for v in B:
            P = projector(K, v)
            p = tr_prod(K, rho, P)
            if p != K.conj(p):
                raise Refusal("a Born weight is not real")
            total = K.add(total, p)
            A = mat_add(K, A, mat_scale(K, p, P))
        if guards and total != K.of(1):
            raise Refusal("Born weights of a basis do not sum to one")
    if A != rho:
        raise Refusal("sum p P - I differs from rho")
    return A


def sample_states(K, d):
    """Trace-one Hermitian test matrices with exact entries."""
    z = K.zero()
    ground = [[K.of(1) if i == j == 0 else z for j in range(d)] for i in range(d)]
    mixed = [[K.of(Fraction(1, d)) if i == j else z for j in range(d)] for i in range(d)]
    weights = [Fraction(2 * (i + 1), d * (d + 1)) for i in range(d)]
    diag = [[K.of(weights[i]) if i == j else z for j in range(d)] for i in range(d)]
    w = K.zeta(1)
    coh = [row[:] for row in mixed]
    coh[0][1] = K.scale(Fraction(1, 2 * d), w)
    coh[1][0] = K.scale(Fraction(1, 2 * d), K.conj(w))
    psi = [K.of(1)] * (d - 1) + [K.of(-1)]
    pure = projector(K, psi)
    return {"ground": ground, "maximally_mixed": mixed, "rational_mixed": diag,
            "cyclotomic_coherence": coh, "pure_sign_flip": pure}


def rational_coords(K, A):
    return [c for r in A for x in r for c in x]


def check_tomography(d):
    K, bases = complete_set(d)
    for name, rho in sample_states(K, d).items():
        reconstruct(K, bases, rho)
    detail = f"{len(sample_states(K, d))} states reconstructed exactly"
    if d in (2, 3):  # Q(i), Q(zeta_3): rational coordinates are real coordinates
        rows = []
        for B in bases:
            for v in B:
                Q = mat_add(K, projector(K, v), mat_scale(K, K.of(Fraction(-1, d)), ident(K, d)))
                rows.append(rational_coords(K, Q))
        r = rank_exact(rows)
        if r != d * d - 1:
            raise Refusal(f"traceless projectors span dimension {r}, not {d * d - 1}")
        detail += f"; traceless projectors span dimension {r} = d^2 - 1"
    return detail


def check_pseudo_density(d):
    K, bases = complete_set(d)
    P = [[projector(K, v) for v in B] for B in bases]
    if d in (2, 3):
        choices = list(itertools.product(range(d), repeat=d + 1))
    else:
        choices = [tuple((t * b + s) % d for b in range(d + 1)) for t in range(d) for s in range(d)][:24]
    I = ident(K, d)
    for ch in choices:
        rho = mat_scale(K, K.of(-1), I)
        for b, j in enumerate(ch):
            rho = mat_add(K, rho, P[b][j])
        if not is_hermitian(K, rho):
            raise Refusal(f"choice {ch}: rho not Hermitian")
        if trace(K, rho) != K.of(1):
            raise Refusal(f"choice {ch}: tr rho = {trace(K, rho)}")
        if tr_prod(K, rho, rho) != K.of(d):
            raise Refusal(f"choice {ch}: tr rho^2 = {tr_prod(K, rho, rho)}")
    return f"{len(choices)} choices: tr rho = 1, tr rho^2 = {d} > 1"


def frame_potential(K, vecs):
    fp = Fraction(0)
    nn = [K.rational(ip(K, v, v)) for v in vecs]
    for a, u in enumerate(vecs):
        for b, v in enumerate(vecs):
            g = K.rational(K.norm2(ip(K, u, v)))
            fp += Fraction(g * g, nn[a] * nn[a] * nn[b] * nn[b])
    return fp


def check_frame_potential(d):
    K, bases = complete_set(d)
    out = []
    for k in range(1, d + 2):
        vecs = sum(bases[:k], [])
        fp = frame_potential(K, vecs)
        if fp != k * (d + k - 1):
            raise Refusal(f"k = {k}: FP = {fp}, not {k * (d + k - 1)}")
        welch = Fraction(2 * (k * d) ** 2, d * (d + 1))
        if fp < welch or (k == d + 1 and fp != welch):
            raise Refusal(f"k = {k}: FP = {fp} against Welch {welch}")
        out.append(str(fp))
    return "FP = " + ", ".join(out) + f" (k = 1..{d + 1}); Welch attained at k = {d + 1}"


def check_frame_potential_not_unbiased():
    K = Cyc(4)
    f = lambda x: K.of(x)
    vecs = std_basis(K, 2) + [[f(3), f(4)], [f(-4), f(3)]]
    fp = frame_potential(K, vecs)
    if fp != 6 + Fraction(98, 625):
        raise AssertionError(fp)
    return f"FP = {fp} > 6 = k (d + k - 1): not unbiased"


# ---------------------------------------------------------------- square roots
def squarefree_ok(f):
    return f != 0 and all(abs(f) % (p * p) for p in range(2, abs(f) + 1))


def conductor(f):
    if f == 1:
        return 1
    return abs(f) if f % 4 == 1 else 4 * abs(f)


def sqrt_in_cyclotomic(f, n):
    """sqrt(f) in Q(zeta_n) from Gauss sums; Refusal if the construction does not apply."""
    if not squarefree_ok(f):
        raise Refusal(f"{f} is not squarefree")
    K = Cyc(n)
    root = K.of(1)
    odd3 = 0
    for p in [p for p in range(2, abs(f) + 1) if abs(f) % p == 0 and _is_prime(p)]:
        if p == 2:
            if n % 8:
                raise Refusal(f"8 does not divide {n}")
            z8 = K.zeta(n // 8)
            root = K.mul(root, K.add(z8, K.conj(z8)))
        else:
            if n % p:
                raise Refusal(f"{p} does not divide {n}")
            root = K.mul(root, gauss_sum(p, K))
            odd3 += p % 4 == 3
    e = ((1 if f < 0 else 0) - odd3) % 4
    if e % 2:
        if n % 4:
            raise Refusal(f"i is not in Q(zeta_{n})")
        root = K.mul(root, K.zeta((n // 4) * e))
    elif e == 2:
        root = K.scale(-1, root)
    if K.mul(root, root) != K.of(f):
        raise Refusal(f"the constructed element squares to {K.mul(root, root)}, not {f}")
    return root


SQUAREFREE = [-1, 2, -2, 3, -3, 5, -5, 6, -6, 7, -7, 10, -11, 13, -15, 21]


def check_sqrt_conductor():
    for f in SQUAREFREE:
        c = conductor(f)
        sqrt_in_cyclotomic(f, c)
        sqrt_in_cyclotomic(f, 2 * c)
    primes = [p for p in range(2, 50) if _is_prime(p)]
    missing = next(p for p in primes if 120 % conductor(p))
    if missing != 7:
        raise Refusal(f"first prime with conductor not dividing 120: {missing}")
    return f"{len(SQUAREFREE)} squarefree f in Q(zeta_c) and Q(zeta_2c); first missing prime at 120: 7"


# ---------------------------------------------------------------- cases
def _valid_cases(slow=False):
    cases = [(f"gauss:p{p}", (lambda p=p: check_gauss(p))) for p in (3, 5, 7, 11, 13)]
    qs = [(3, 1), (5, 1), (7, 1)] + ([(3, 2), (5, 2), (3, 3)] if slow else [])
    cases += [(f"weil:q{p ** k}", (lambda p=p, k=k: verify_weil(GF(p, k)))) for p, k in qs]
    cases += [(f"chirp_mubs:d{d}", (lambda d=d: check_chirp(d))) for d in (3, 5, 7)]
    if slow:
        def gf9():
            K, b = chirp_bases_field(GF(3, 2))
            return f"q = 9: {verify_mub_gram(K, b)} pairings"
        cases.append(("chirp_mubs:q9", gf9))
    cases.append(("lean_d3_table", check_lean_d3_table))
    cases += [(f"tomography:d{d}", (lambda d=d: check_tomography(d))) for d in (2, 3, 5)]
    cases += [(f"pseudo_density:d{d}", (lambda d=d: check_pseudo_density(d))) for d in (2, 3, 5)]
    cases += [(f"frame_potential:d{d}", (lambda d=d: check_frame_potential(d))) for d in (2, 3, 5)]
    cases.append(("frame_potential:not_unbiased", check_frame_potential_not_unbiased))
    cases.append(("sqrt_conductor", check_sqrt_conductor))
    return cases


def _refusal_cases():
    def z9_ring():
        K, b = chirp_bases_ring(9)
        verify_mub_gram(K, b)

    def gf9_reducible():
        GF(3, 2, modulus=[2, 0, 1])

    def gf9_reducible_forced():
        verify_weil(GF(3, 2, modulus=[2, 0, 1], check=False))

    def forged_gram():
        check_lean_d3_table(lambda b, j, c, k: 0 if (b, j, c, k) == (1, 0, 2, 1) else gram3(b, j, c, k))

    def incomplete_family():
        K, bases = chirp_bases_prime(3)
        reconstruct(K, bases[:3], sample_states(K, 3)["ground"])

    def not_trace_one():
        K, bases = chirp_bases_prime(3)
        rho = ident(K, 3)
        reconstruct(K, bases, rho)

    def float_entry():
        K, bases = chirp_bases_prime(3)
        rho = sample_states(K, 3)["ground"]
        rho[0][0] = (1.0, 0)
        reconstruct(K, bases, rho)

    def sqrt7_wrong_field():
        sqrt_in_cyclotomic(7, 7)

    def gf2():
        verify_weil(GF(2, 1))

    def gf9_reducible_identity():
        verify_weil(GF(3, 2, modulus=[2, 0, 1], check=False, strict_trace=False),
                    quadratic_only=True)

    def incomplete_family_identity():
        K, bases = chirp_bases_prime(3)
        reconstruct(K, bases[:3], sample_states(K, 3)["ground"], guards=False)

    def not_trace_one_identity():
        K, bases = chirp_bases_prime(3)
        reconstruct(K, bases, mat_scale(K, K.of(2), sample_states(K, 3)["ground"]), guards=False)

    return [("refusal:characteristic_two", gf2), ("refusal:ring_z9_not_a_field", z9_ring),
            ("refusal:gf9_reducible_modulus", gf9_reducible),
            ("refusal:gf9_reducible_modulus_forced", gf9_reducible_forced),
            ("refusal:forged_gram_entry", forged_gram),
            ("refusal:inversion_incomplete_family", incomplete_family),
            ("refusal:inversion_not_trace_one", not_trace_one),
            ("refusal:gf9_reducible_modulus_weil_identity_fails", gf9_reducible_identity),
            ("refusal:inversion_incomplete_family_a_ne_rho", incomplete_family_identity),
            ("refusal:inversion_not_trace_one_a_ne_rho", not_trace_one_identity),
            ("refusal:float_entry", float_entry),
            ("refusal:sqrt7_in_q_zeta7", sqrt7_wrong_field)]


def run_cases(slow=False):
    out = []
    for name, fn in _valid_cases(slow):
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
    ap.add_argument("--slow", action="store_true", help="also q = 9, 25, 27")
    args = ap.parse_args(argv)
    res = run_cases(args.slow)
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
              f"({na} valid accepted, {nr} adversarial refused) FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
