#!/usr/bin/env python3
"""Exact check of modular data and central charges of pinned ribbon categories, Frobenius-Schur
indicators by two routes, quantum and classical recoupling symbols, the Ising braid image, and
finite-group commuting and surface-group counts. Every figure is FINITE_COMPUTATION.

Sources (read-only references, statements reconstructed; no legacy data file is loaded):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_fusion_categories/src/modular.rs (S~, T, the modular relations, Verlinde,
  Gauss-Milgram mod 4 and mod 8 with a positive D, Bantay's indicator, the ground-state
  count), src/fusion_category.rs (the indicator d_a [F^{aaa}_a]_00), src/braided.rs (the
  twist theta_a = (1/d_a) sum_c d_c R^{aa}_c and the balancing relation), src/su2_level.rs
  (the algebraic Racah gauge, tree-weight metrics, R^{ab}_c), src/braid_group.rs (bounded
  closure, projective normal form), src/catalog.rs,
  code/rust/tests/core_fusion_categories/anyon_models.rs and ising.rs (pinned values,
  conjugates, the other spherical structure, symmetric braidings, cyclic pointed models,
  field refusals, the braid image and its Majorana witness),
  code/rust/core_general_relativity/src/spin_foam.rs and
  code/rust/tests/core_general_relativity/finite_physics.rs (level-2 q-Racah F, all 81
  sectors), code/rust/core_lie_theory/src/finite_group.rs and
  code/rust/tests/core_lie_theory/finite_group.rs (tables, classes, commuting pairs,
  commutator subgroups, quotients, the Latin-square loop).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/rust/src/fusion_categories/modular.rs and su2_level.rs (twins),
  code/rust/src/general_relativity/spin_foam.rs (level-2 Racah; the raw symbol
  {0 1 1; 1 0 0}), lean4/FrontierClassical6j.lean and
  dag/derivations/33_loop_quantum_gravity/tfq_2308_lqg_6j_exact_and_pentagon_target.md (the
  classical 6j ranges and counts), dag/derivations/18_finite_topological/tfq_0044_*.md and
  tfq_0050_*.md (Fibonacci weighted unitarity, the ribbon catalog, SU(3)_2),
  code/python/src/fqcd/strong_coupling_area_law.py, code/rust/src/fqcd/strong_coupling_area_law.rs,
  code/rust/tests/fqcd_strong_coupling_area_law_test.rs and
  dag/derivations/14_finite_gauge/tfq_1051_fgauge_mednykh_2d_yang_mills.md (the surface counts).

Carriers. Q(zeta_n) is `Cyc` of scripts/check_odd_prime_mubs.py; fusion tables, the
multiplicity-free `Category` (F and R), the pinned models, the pentagon and hexagon scans, the
q-Racah level-2 table (`ising_f`, `six_j_radical`, `s2*` over Q(sqrt 2)) and `verify_dimensions`
are reused from scripts/check_fusion_pentagon.py; the quadratic Gauss sum and `sqrt_in_cyclotomic`
from check_odd_prime_mubs.py. Signs of real elements of Q(zeta_n) are certified by rational
intervals: pi from Machin's formula with alternating-series bounds, cos by its Taylor series
with the Lagrange remainder. Finite groups are Cayley tables of ints.

Checks (valid controls):
- modular: for Ising (Q(zeta_16)), Fibonacci (Q(zeta_10)), semion (Q(i) and Q(zeta_8)),
  toric code, three-fermion, D(Z_3), Z_3 and Z_5 pointed: twists from R and d agree with the
  pinned twists and satisfy balancing; S~ is symmetric, of full rank, S~^2 = D^2 C,
  S~ S~^dagger = D^2 I, (S~ T)^3 = p_+ S~^2, Verlinde reproduces the ring and S~_0a = d_a.
  Central charges: Fibonacci 14/5 mod 4 (conjugate 6/5); Ising 1/2 mod 8 with D = 2, the other
  spherical structure d_s = -sqrt 2 gives 9/2, the conjugate 15/2, Ising over Q(zeta_32) 1/2;
  semion 1 mod 4 and mod 8 with D = sqrt 2, anti-semion 3; toric code p_+ = 2, c = 0; three
  fermion p_+ = -2, c = 4 mod 8; D(Z_3) D^2 = 9, p_+ = 3, c = 0. Ground states
  sum_a (D/d_a)^(2g-2): Fibonacci 1, 2, 5, 15; Ising 1, 3, 10, 36; semion 1, 2, 4, 8; toric
  1, 4, 16, 64; D(Z_3) 9, 81 at g = 1, 2.
- gauge: a Fibonacci vertex gauge (u^{tt}_1 = 2, u^{tt}_t = 3) changes F ([F^{ttt}_t]_{1t}
  scaled by 2/9), keeps the pentagon, both hexagons, the twists, S~, p_+ and the F-route
  indicator, and the inverse gauge returns F.
- cyclic_pointed: Z_n with theta_a = zeta_n^(k a^2): p_+ equals the quadratic Gauss sum
  G(k) = sum_x zeta_n^(k x^2), equal to (k/n) g_n with g_n of check_odd_prime_mubs.py; Z_3
  (k = 1, 2) c = 2 mod 4; Z_5 with D = g_5 (certified positive) c = 0 for k = 1, 4 and 4 for
  k = 2, 3; Z_7 over Q(zeta_28) with D = sqrt 7 from sqrt_in_cyclotomic (sign certified) c = 2
  for k = 1, 2, 4 and 6 for k = 3, 5, 6.
- indicators: d_a [F^{aaa}_a]_00 against Bantay's (1/D^2) sum N_bc^a d_b d_c (theta_b/theta_c)^2
  on every model: semion -1, semion with d = -1 gives +1, anti-semion -1, Ising all +1,
  Ising with d_s = -sqrt 2 gives nu_s = -1, Fibonacci +1, Z_3 labels 1, 2 give 0.
- catalog: D^2 of Ising 4, semion 2, Z_2 x Z_2 4; D(Z_n) rank n^2 for n = 2, 3, 4 (modular);
  twist parities toric [0,0,0,1], three-fermion [0,1,1,1]; SU(3)_2 as the declared product
  Fib x Z_3 with labels (0,0),(1,0),(0,1),(2,0),(0,2),(1,1): (1,0)(1,0) = (2,0) + (0,1),
  d_(1,0)^2 = d_(0,1) + d_(2,0) = 1 + phi; the Ising d_s = -sqrt 2 structure is not the
  Frobenius-Perron one (sign certified).
- su2_level: SU(2)_k for k = 1..4 (5 and 6 with --slow) over Q(zeta_(8(k+2))) in the algebraic
  Racah gauge: unit laws, pentagon, both hexagons (the path scans of check_fusion_pentagon.py),
  weighted unitarity F^dagger G_left F = G_right with the tree weights, twists from R equal
  zeta_(4(k+2))^(a(a+2)), modular data verified, c = 3k/(k+2) mod 4; level 3: {0, 2} closes as
  Fibonacci.
- fibonacci_racah: at level 3 on labels {0, 2}: F = [F^{222}_2] has entries in Q(phi) (solved
  as rational pairs), (F^T F)_00 != 1, (F^T F)_02 != 0, F_02 != F_20, F^T G F = G for the tree
  weight G, det F = -1, phi (phi - 1) = 1.
- su2_level2_racah: the q-Racah F of check_fusion_pentagon.py on all 81 sectors (a, b, c, d):
  every nonempty block is orthogonal; the raw symbol {0 1 1; 1 0 0} has square sqrt(2)/2 and no
  square root in Q(sqrt 2) (refused by s2sqrt) while [F^{011}_0]_{10} = 1.
- classical_6j: Racah's single sum S over integer factorials, the symbol S sqrt(P) with P the
  four triangle factors kept as a multiset of faces: 3418 admissible tuples with twice-spins
  <= 6; S and the face multiset invariant under the four generators, which generate a group of
  24 position permutations (closed, every element checked); orthogonality on the 1928 tuples
  of the source enumeration (the y-dependent root factors out exactly); Biedenharn-Elliott on
  every admissible tuple with twice-spins <= 3 and the four instances up to 6, with both sides'
  leftover root faces compared as multisets.
- ising_braid: the generators on four sigmas with total charge 1 from F and R
  (sigma_1 = diag R^{ss}, sigma_2 = F diag R^{ss} F^-1, sigma_3 = sigma_1) equal
  zeta_16^-1 S, zeta_16^-1 H S H, zeta_16^-1 S; the braid relations and the full twist
  zeta_16^-4; the Jordan-Wigner Majoranas satisfy the Clifford relations and
  zeta_16 (1 - gamma_i gamma_(i+1))/sqrt 2 restricted to {|00>, |11>} reproduces them; the
  closure has 192 elements and 24 projectively, contains S, H, X and not T. The closure list is
  re-verified by a checker (unit, closed under the generators, a word for every element).
- groups: tables of S3, S4, A4, D4, D5, C6, A5, Q8 (the table of the Lean module), SL(2,3),
  SL(2,5) checked for closure, unit, inverses and (order <= 60) associativity; commuting pairs
  = |G| k(G); Q8 40 and probability 5/8, S3 1/2; class equations (S4 1 + 3 + 6 + 6 + 8, Q8 and
  D4 2 + 2 + 2 + 2); commutator subgroups and abelianisations; S4/V4 has order 6 with the order
  census of S3; quotients of S3 by a non-normal subgroup and by a non-subgroup are refused.
- mednykh: N_g = #{prod [a_i, b_i] = 1} by convolution of the commutator distribution, g = 1, 2,
  3, against |G|^(2g-1) sum_R d_R^(2-2g) for the typed degree lists (checked: sum d^2 = |G|,
  count = k(G), number of 1s = |G/[G,G]|): Q8 40, 2176; S3 18, 486; SL(2,5) 1080 at g = 1 and
  3309120 at g = 2; Q8 c(1) = 40, c(-1) = 24. The g = 2 counts of Q8, S3 and D4 are re-verified
  by brute force over all 4-tuples.

Refusals: a forged central charge, a D with the wrong square, a D of the wrong sign, a
symmetric braiding (trivial Z_2, sVec: S~ of rank 1), Ising, Fibonacci and SU(2)_3 over
Q(zeta_8), a forged closure list (one element dropped), a closure bound below the order, the
Latin-square loop (not associative), a monoid without inverses, a constant table, a wrong
degree list, a forged surface count, a float entry, a level above the bound.

Not checked: braid relations on mixed words with psi and the unit; the Fibonacci braid image;
Sigma(1080) and the binary octahedral group; any physical reading of a central charge or count;
the general Frobenius-Mednykh formula, which needs column orthogonality.

Usage: python3 scripts/check_modular_recoupling.py [--json] [--slow]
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


# Fusion tables, categories, pinned models and scans from check_fusion_pentagon.py; its
# Q(zeta_n) carrier and Gauss sums are those of check_odd_prime_mubs.py.
_fp = _load("fusion_pentagon_for_modular_recoupling", "scripts/check_fusion_pentagon.py")
_mubs = _fp._mubs
Cyc = _mubs.Cyc
Category = _fp.Category
Table = _fp.Table
k_one, k_neg, k_inv, k_is_zero, zeta = _fp.k_one, _fp.k_neg, _fp.k_inv, _fp.k_is_zero, _fp.zeta


class Refusal(Exception):
    """An input or a claim was rejected."""


class CheckFailure(Exception):
    """A valid control did not give its stated value."""


def expect(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def _guard(fn, *args, **kw):
    """Run a reused routine; its refusals become refusals of this script."""
    try:
        return fn(*args, **kw)
    except (_fp.Refusal, _mubs.Refusal) as exc:
        raise Refusal(str(exc)) from exc


def _exact(x):
    if type(x) is bool or not isinstance(x, (int, Fraction)):
        raise Refusal(f"entry {x!r} is not an exact int or Fraction")
    return Fraction(x)


# ================================================================ real signs in Q(zeta_n)
def _atan_bounds(x, terms):
    s, sign, p = Fraction(0), 1, x
    partial = []
    for k in range(terms + 1):
        s += sign * p / (2 * k + 1)
        partial.append(s)
        sign, p = -sign, p * x * x
    a, b = partial[-2], partial[-1]
    return min(a, b), max(a, b)


def pi_bounds(terms):
    """Machin: pi = 16 atan(1/5) - 4 atan(1/239), each atan between consecutive partial sums."""
    lo5, hi5 = _atan_bounds(Fraction(1, 5), terms)
    lo239, hi239 = _atan_bounds(Fraction(1, 239), terms)
    return 16 * lo5 - 4 * hi239, 16 * hi5 - 4 * lo239


def _round_down(x, bits):
    return Fraction((x.numerator << bits) // x.denominator, 1 << bits)


def _round_up(x, bits):
    return -_round_down(-x, bits)


def cos_bounds(lo, hi, terms, bits):
    """cos on [lo, hi] with 0 <= lo <= hi <= 4: Taylor at lo, Lagrange remainder, |cos'| <= 1."""
    t, term, x2 = Fraction(0), Fraction(1), lo * lo
    for k in range(terms):
        t += term
        term = -term * x2 / ((2 * k + 1) * (2 * k + 2))
    err = abs(term) + (hi - lo)
    return _round_down(t - err, bits), _round_up(t + err, bits)


def real_sign(K, a, max_rounds=6):
    """Sign of a real element of Q(zeta_n) under zeta_n = exp(2 pi i / n), certified by an
    interval that excludes 0; Refusal for a non-real element."""
    if K.conj(a) != a:
        raise Refusal("element is not real")
    if k_is_zero(a):
        return 0
    for r in range(max_rounds):
        terms, bits = 20 * (r + 1), 64 * (r + 1)
        plo, phi = pi_bounds(terms)
        lo = hi = Fraction(0)
        for j, c in enumerate(a):
            if c == 0:
                continue
            m = min(j, K.n - j)
            clo, chi = cos_bounds(2 * m * plo / K.n, 2 * m * phi / K.n, terms + 10, bits)
            if c > 0:
                lo, hi = lo + c * clo, hi + c * chi
            else:
                lo, hi = lo + c * chi, hi + c * clo
        if lo > 0:
            return 1
        if hi < 0:
            return -1
    raise Refusal("sign not decided within the precision budget")


# ================================================================ matrices over K
def mmul(K, A, B):
    n, m, p = len(A), len(B), len(B[0])
    out = []
    for i in range(n):
        row = []
        for j in range(p):
            s = K.zero()
            for t in range(m):
                if not k_is_zero(A[i][t]) and not k_is_zero(B[t][j]):
                    s = K.add(s, K.mul(A[i][t], B[t][j]))
            row.append(s)
        out.append(row)
    return out


def adjoint(K, A):
    return [[K.conj(A[j][i]) for j in range(len(A))] for i in range(len(A[0]))]


def transpose(A):
    return [[A[j][i] for j in range(len(A))] for i in range(len(A[0]))]


def scalar_mat(K, n, c):
    return [[c if i == j else K.zero() for j in range(n)] for i in range(n)]


def mscale(K, c, A):
    return [[K.mul(c, x) for x in row] for row in A]


def rank(K, A):
    M = [list(row) for row in A]
    r = 0
    for c in range(len(M[0])):
        piv = next((i for i in range(r, len(M)) if not k_is_zero(M[i][c])), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = k_inv(K, M[r][c])
        M[r] = [K.mul(inv, x) for x in M[r]]
        for i in range(len(M)):
            if i != r and not k_is_zero(M[i][c]):
                f = M[i][c]
                M[i] = [K.sub(x, K.mul(f, y)) for x, y in zip(M[i], M[r])]
        r += 1
    return r


def kdiv(K, a, b):
    return K.mul(a, k_inv(K, b))


def kpow(K, a, e):
    out = k_one(K)
    base = a if e >= 0 else k_inv(K, a)
    for _ in range(abs(e)):
        out = K.mul(out, base)
    return out


def root_angle(K, x):
    """t in [0, 1) with x = exp(2 pi i t), or Refusal when x is not a root of unity of K."""
    for j in range(K.n):
        z = K.zeta(j)
        if x == z:
            return Fraction(j, K.n)
        if x == k_neg(K, z):
            return (Fraction(j, K.n) + Fraction(1, 2)) % 1
    raise Refusal("not a root of unity of the field")


# ================================================================ ribbon and modular data
class Ribbon:
    """Fusion table, dimensions and twists over K; optionally the Category they come from."""

    def __init__(self, K, T, dims, twists, cat=None, name=""):
        self.K, self.T, self.r, self.cat, self.name = K, T, T.rank, cat, name
        if len(dims) != T.rank or len(twists) != T.rank:
            raise Refusal("dimension or twist list does not match the rank")
        self.dims, self.twists = list(dims), list(twists)
        dual = _fp.dual_labels(T)
        if isinstance(dual, tuple):
            raise Refusal(f"table has no duality: {dual}")
        self.dual = dual
        for a in range(self.r):
            if k_is_zero(self.twists[a]) or k_is_zero(self.dims[a]):
                raise Refusal(f"zero dimension or twist at {a}")

    @property
    def d2(self):
        K = self.K
        s = K.zero()
        for d in self.dims:
            s = K.add(s, K.mul(d, d))
        return s

    @property
    def p_plus(self):
        K = self.K
        s = K.zero()
        for d, t in zip(self.dims, self.twists):
            s = K.add(s, K.mul(K.mul(d, d), t))
        return s


def twists_from_r(cat, dims):
    """theta_a = (1/d_a) sum_c d_c R^{aa}_c (multiplicity free)."""
    K, T = cat.K, cat.T
    out = []
    for a in range(T.rank):
        s = K.zero()
        for c in T.fuse(a, a):
            s = K.add(s, K.mul(dims[c], cat.R[(a, a, c)]))
        out.append(kdiv(K, s, dims[a]))
    return out


def balancing_defects(cat, twists):
    K, T = cat.K, cat.T
    out = []
    for a in range(T.rank):
        for b in range(T.rank):
            for c in T.fuse(a, b):
                lhs = K.mul(cat.R[(a, b, c)], cat.R[(b, a, c)])
                rhs = kdiv(K, twists[c], K.mul(twists[a], twists[b]))
                if lhs != rhs:
                    out.append((a, b, c))
    return out


def ribbon_of(cat, dims, name=""):
    _guard(_fp.verify_dimensions, cat, dims)
    tw = twists_from_r(cat, dims)
    if balancing_defects(cat, tw):
        raise Refusal(f"{name}: balancing fails")
    return Ribbon(cat.K, cat.T, dims, tw, cat, name)


def s_tilde(rb):
    K, T, r = rb.K, rb.T, rb.r
    wt = [K.mul(d, t) for d, t in zip(rb.dims, rb.twists)]
    tinv = [k_inv(K, t) for t in rb.twists]
    S = []
    for a in range(r):
        row = []
        for b in range(r):
            s = K.zero()
            for c in range(r):
                n = T.at(a, rb.dual[b], c)
                if n:
                    s = K.add(s, K.scale(n, wt[c]))
            row.append(K.mul(s, K.mul(tinv[a], tinv[b])))
        S.append(row)
    return S


def modular_defects(rb):
    """The first failing relation of modular.rs `verify`, or None. Returns (S, None) or raises."""
    K, T, r = rb.K, rb.T, rb.r
    d2 = rb.d2
    if k_is_zero(d2):
        raise Refusal("D^2 = 0")
    S = s_tilde(rb)
    for a in range(r):
        for b in range(a + 1, r):
            if S[a][b] != S[b][a]:
                raise Refusal(f"S~ not symmetric at {(a, b)}")
    rk = rank(K, S)
    if rk < r:
        raise Refusal(f"degenerate braiding: S~ has rank {rk} of {r}")
    S2 = mmul(K, S, S)
    C = [[d2 if rb.dual[a] == b else K.zero() for b in range(r)] for a in range(r)]
    if S2 != C:
        raise Refusal("S~^2 != D^2 C")
    if mmul(K, S, adjoint(K, S)) != scalar_mat(K, r, d2):
        raise Refusal("S~ S~^dagger != D^2 I")
    ST = [[K.mul(S[a][b], rb.twists[b]) for b in range(r)] for a in range(r)]
    if mmul(K, mmul(K, ST, ST), ST) != mscale(K, rb.p_plus, S2):
        raise Refusal("(S~ T)^3 != p_+ S~^2")
    w = [k_inv(K, K.mul(d2, S[0][x])) for x in range(r)]
    Sc = [[K.conj(x) for x in row] for row in S]
    for a in range(r):
        for b in range(r):
            P = [K.mul(K.mul(S[a][x], S[b][x]), w[x]) for x in range(r)]
            for c in range(r):
                s = K.zero()
                for x in range(r):
                    s = K.add(s, K.mul(P[x], Sc[c][x]))
                if s != K.of(T.at(a, b, c)):
                    raise Refusal(f"Verlinde fails at {(a, b, c)}")
    for a in range(r):
        if S[0][a] != rb.dims[a]:
            raise Refusal(f"S~_0{a} != d_{a}")
    return S


def central_charge_mod4(rb):
    K = rb.K
    return 4 * root_angle(K, kdiv(K, K.mul(rb.p_plus, rb.p_plus), rb.d2)) % 4


def central_charge_mod8(rb, D):
    K = rb.K
    if K.mul(D, D) != rb.d2:
        raise Refusal("the supplied D does not satisfy D^2 = sum d^2")
    if real_sign(K, D) <= 0:
        raise Refusal("the supplied D is not positive")
    return 8 * root_angle(K, kdiv(K, rb.p_plus, D)) % 8


def bantay(rb, a):
    K, T, r = rb.K, rb.T, rb.r
    s = K.zero()
    for b in range(r):
        for c in range(r):
            n = T.at(b, c, a)
            if n:
                ratio = kdiv(K, rb.twists[b], rb.twists[c])
                s = K.add(s, K.scale(n, K.mul(K.mul(rb.dims[b], rb.dims[c]), K.mul(ratio, ratio))))
    v = kdiv(K, s, rb.d2)
    for x in (1, -1, 0):
        if v == K.of(x):
            return x
    raise Refusal(f"Bantay sum of {a} is not -1, 0 or 1")


def fs_from_f(rb, a):
    if rb.dual[a] != a:
        return 0
    K = rb.K
    v = K.mul(rb.dims[a], rb.cat.f((a, a, a, a), 0, 0))
    for x in (1, -1):
        if v == K.of(x):
            return x
    raise Refusal(f"d_a F^{{aaa}}_a[0,0] of {a} is not a sign")


def ground_states(rb, g):
    K = rb.K
    s = K.zero()
    for d in rb.dims:
        s = K.add(s, kpow(K, kdiv(K, rb.d2, K.mul(d, d)), g - 1))
    v = K.rational(s) if not any(s[1:]) else None
    if v is None or Fraction(v).denominator != 1 or v < 0:
        raise Refusal("ground-state count is not a non-negative integer")
    return int(v)


# ---------------------------------------------------------------- models
def conjugate(cat, dims, name):
    K = cat.K
    c2 = Category(K, cat.T, lambda lab, e, f: K.conj(cat.f(lab, e, f)), lambda v: K.conj(cat.R[v]))
    return ribbon_of(c2, [K.conj(d) for d in dims], name)


def semion_cat(K):
    _guard(_fp.require_root, K, 4)
    return Category(K, _fp.pointed_table([2])[0],
                    lambda lab, e, f: K.of(-1) if lab == (1, 1, 1, 1) else k_one(K),
                    lambda v: zeta(K, 4, 1) if v == (1, 1, 0) else k_one(K))


def fibonacci_cat(K):
    _guard(_fp.require_root, K, 10)
    z = lambda k: zeta(K, 10, k)
    phi = K.add(z(1), z(-1))
    inv = K.sub(phi, k_one(K))

    def F(labels, e, f):
        if labels == (1, 1, 1, 1):
            return {(0, 0): inv, (1, 0): inv, (1, 1): k_neg(K, inv)}.get((e, f), k_one(K))
        return k_one(K)
    return Category(K, _fp.fibonacci_table(), F,
                    lambda v: {(1, 1, 0): z(-4), (1, 1, 1): z(3)}.get(v, k_one(K))), phi


def ribbons():
    """Every ribbon fixture with its pinned values."""
    ms = _fp.models()
    out = {}
    for name in ("ising", "fibonacci", "semion", "toric_code", "three_fermion", "double_z3",
                 "z3_k1", "z3_k2", "z5_k1", "z5_k2", "z5_k3", "z5_k4"):
        cat, dims, _ = ms[name]
        out[name] = ribbon_of(cat, dims, name)
    ising, idims, idata = ms["ising"]
    K16 = ising.K
    out["ising_other"] = ribbon_of(ising, [k_one(K16), k_neg(K16, idata["sqrt2"]), k_one(K16)], "ising_other")
    out["ising_conj"] = conjugate(ising, idims, "ising_conj")
    i32, d32, _ = _guard(_fp.ising_model, Cyc(32))
    out["ising_q32"] = ribbon_of(i32, d32, "ising_q32")
    fib, fdims, _ = ms["fibonacci"]
    out["fibonacci_conj"] = conjugate(fib, fdims, "fibonacci_conj")
    sem, sdims, _ = ms["semion"]
    out["anti_semion"] = conjugate(sem, sdims, "anti_semion")
    out["semion_d_minus"] = ribbon_of(sem, [k_one(sem.K), sem.K.of(-1)], "semion_d_minus")
    s8 = semion_cat(Cyc(8))
    out["semion_q8"] = ribbon_of(s8, [k_one(s8.K)] * 2, "semion_q8")
    return out


PINNED_TWISTS = {
    # name: list of (order, exponent) with theta_a = zeta_order^exponent, or sign for order 2
    "ising": [(16, 0), (16, 1), (16, 8)],
    "fibonacci": [(10, 0), (10, 4)],
    "semion": [(4, 0), (4, 1)],
    "toric_code": [(2, 0), (2, 0), (2, 0), (2, 1)],
    "three_fermion": [(2, 0), (2, 1), (2, 1), (2, 1)],
    "ising_other": [(16, 0), (16, 9), (16, 8)],
}

CENTRAL_MOD4 = {"fibonacci": Fraction(14, 5), "fibonacci_conj": Fraction(6, 5), "ising": Fraction(1, 2),
                "ising_other": Fraction(1, 2), "ising_conj": Fraction(7, 2), "semion": Fraction(1),
                "anti_semion": Fraction(3), "toric_code": Fraction(0), "three_fermion": Fraction(0),
                "double_z3": Fraction(0), "z3_k1": Fraction(2), "z3_k2": Fraction(2)}

GROUND_STATES = {"fibonacci": [1, 2, 5, 15], "ising": [1, 3, 10, 36], "semion": [1, 2, 4, 8],
                 "toric_code": [1, 4, 16, 64], "double_z3": [1, 9, 81]}

INDICATORS = {"semion": [1, -1], "semion_d_minus": [1, 1], "anti_semion": [1, -1],
              "ising": [1, 1, 1], "ising_other": [1, -1, 1], "fibonacci": [1, 1],
              "z3_k1": [1, 0, 0], "toric_code": [1, 1, 1, 1], "three_fermion": [1, 1, 1, 1]}


def verify_central_claim(rb, claimed, D=None):
    """Checker of a claimed central charge: recompute from p_+ and D^2 and compare."""
    actual = central_charge_mod4(rb) if D is None else central_charge_mod8(rb, D)
    if Fraction(claimed) != actual:
        raise Refusal(f"{rb.name}: claimed c = {claimed}, recomputed {actual}")
    return actual


def check_modular():
    rbs = ribbons()
    lines = []
    for name, rb in rbs.items():
        modular_defects(rb)
        K = rb.K
        if name in PINNED_TWISTS:
            want = [zeta(K, o, e) for o, e in PINNED_TWISTS[name]]
            expect(rb.twists == want, f"{name}: twists {rb.twists}")
        if name in CENTRAL_MOD4:
            verify_central_claim(rb, CENTRAL_MOD4[name])
    two = lambda rb: rb.K.of(2)
    expect(verify_central_claim(rbs["ising"], Fraction(1, 2), two(rbs["ising"])) == Fraction(1, 2), "ising mod 8")
    expect(verify_central_claim(rbs["ising_other"], Fraction(9, 2), two(rbs["ising_other"])) == Fraction(9, 2), "other")
    expect(verify_central_claim(rbs["ising_conj"], Fraction(15, 2), two(rbs["ising_conj"])) == Fraction(15, 2), "conj")
    expect(verify_central_claim(rbs["ising_q32"], Fraction(1, 2), two(rbs["ising_q32"])) == Fraction(1, 2), "q32")
    K8 = rbs["semion_q8"].K
    sqrt2 = K8.add(K8.zeta(1), K8.zeta(7))
    expect(verify_central_claim(rbs["semion_q8"], 1, sqrt2) == 1, "semion mod 8")
    expect(verify_central_claim(rbs["toric_code"], 0, two(rbs["toric_code"])) == 0, "toric mod 8")
    expect(verify_central_claim(rbs["three_fermion"], 4, two(rbs["three_fermion"])) == 4, "3f mod 8")
    dz3 = rbs["double_z3"]
    expect(dz3.d2 == dz3.K.of(9) and dz3.p_plus == dz3.K.of(3) and dz3.r == 9, "D(Z3) data")
    expect(verify_central_claim(dz3, 0, dz3.K.of(3)) == 0, "D(Z3) mod 8")
    expect(rbs["toric_code"].p_plus == rbs["toric_code"].K.of(2), "toric p+")
    expect(rbs["three_fermion"].p_plus == rbs["three_fermion"].K.of(-2), "three-fermion p+")
    expect(s_tilde(rbs["toric_code"]) == [[(x,) for x in row] for row in _fp.TORIC_S], "toric S~")
    fib = rbs["fibonacci"]
    Kf = fib.K
    phi = fib.dims[1]
    expect(s_tilde(fib) == [[k_one(Kf), phi], [phi, Kf.of(-1)]], "Fibonacci S~")
    expect(Kf.mul(fib.p_plus, fib.p_plus) == Kf.mul(fib.d2, zeta(Kf, 10, 7)), "Fibonacci p+^2 = D^2 zeta^7")
    for name, want in GROUND_STATES.items():
        got = [ground_states(rbs[name], g) for g in range(len(want))]
        expect(got == want, f"{name}: ground states {got}")
    lines.append(f"{len(rbs)} ribbon fixtures modular (S~ symmetric, full rank, S~^2 = D^2 C, unitary, "
                 f"(S~T)^3 = p+ S~^2, Verlinde); c: Fib 14/5 (conj 6/5) mod 4, Ising 1/2, 9/2, 15/2 mod 8, "
                 f"semion 1 mod 8, toric 0, three-fermion 4, D(Z3) 0; ground states {GROUND_STATES}")
    return "; ".join(lines)


def check_gauge():
    fib, phi = fibonacci_cat(Cyc(10))
    K = fib.K
    T = fib.T
    u = {(1, 1, 0): K.of(2), (1, 1, 1): K.of(3)}
    U = lambda a, b, c: u.get((a, b, c), k_one(K))

    def gauged(cat, U):
        def F(lab, e, f):
            a, b, c, d = lab
            return K.mul(cat.f(lab, e, f), kdiv(K, K.mul(U(a, b, e), U(e, c, d)), K.mul(U(b, c, f), U(a, f, d))))

        def R(v):
            a, b, c = v
            return K.mul(cat.R[v], kdiv(K, U(b, a, c), U(a, b, c)))
        return Category(K, cat.T, F, R)
    g = gauged(fib, U)
    expect(g.f((1, 1, 1, 1), 0, 1) == K.mul(K.of(Fraction(2, 9)), fib.f((1, 1, 1, 1), 0, 1)), "F'[0,1] = 2/9 F[0,1]")
    expect(any(g.f(l, e, f) != fib.f(l, e, f) for l, (rows, cols, _) in fib.blocks.items()
               for e in rows for f in cols), "gauge left F unchanged")
    expect(_fp.pentagon_defects(g) == [] and _fp.hexagon_defects(g, "direct") == []
           and _fp.hexagon_defects(g, "mirror") == [], "gauged data fail pentagon or hexagon")
    dims = [k_one(K), phi]
    r0, r1 = ribbon_of(fib, dims, "fib"), ribbon_of(g, dims, "fib_gauged")
    expect(r0.twists == r1.twists and s_tilde(r0) == s_tilde(r1) and r0.p_plus == r1.p_plus, "modular data moved")
    expect(fs_from_f(r0, 1) == fs_from_f(r1, 1) == 1, "indicator moved")
    back = gauged(g, lambda a, b, c: k_inv(K, U(a, b, c)))
    expect(all(back.f(l, e, f) == fib.f(l, e, f) for l, (rows, cols, _) in fib.blocks.items()
               for e in rows for f in cols), "inverse gauge does not return F")
    return "Fibonacci gauge (2, 3): F' differs, F'[0,1] = (2/9) F[0,1], pentagon and hexagons hold, twists, S~, p+ and nu kept, inverse returns F"


# ---------------------------------------------------------------- cyclic pointed models
def legendre(k, p):
    s = pow(k % p, (p - 1) // 2, p)
    return -1 if s == p - 1 else s


def cyclic_pointed(n, k, K):
    if K.n % n:
        raise Refusal(f"Q(zeta_{K.n}) lacks the {n}-th roots of unity")
    T = _fp.pointed_table([n])[0]
    tw = [K.zeta((K.n // n) * (k * a * a % n)) for a in range(n)]
    return Ribbon(K, T, [k_one(K)] * n, tw, None, f"Z{n}_k{k}")


def quadratic_gauss(n, k, K):
    s = K.zero()
    for x in range(n):
        s = K.add(s, K.zeta((K.n // n) * (k * x * x % n)))
    return s


CYCLIC_MOD8 = {5: {1: 0, 2: 4, 3: 4, 4: 0}, 7: {1: 2, 2: 2, 3: 6, 4: 2, 5: 6, 6: 6}}


def positive_sqrt(K, f, n):
    root = _guard(_mubs.sqrt_in_cyclotomic, f, n)
    K2 = Cyc(n)
    expect(K2.n == K.n, "field mismatch")
    return root if real_sign(K, root) > 0 else k_neg(K, root)


def check_cyclic_pointed():
    out = []
    for n, K in ((3, Cyc(12)), (5, Cyc(5)), (7, Cyc(28))):
        g1 = _mubs.gauss_sum(n, K)
        D = None if n == 3 else (g1 if n == 5 else positive_sqrt(K, 7, 28))
        if n == 5:
            expect(real_sign(K, g1) == 1, "g_5 > 0")
        for k in range(1, n):
            rb = cyclic_pointed(n, k, K)
            modular_defects(rb)
            G = quadratic_gauss(n, k, K)
            expect(rb.p_plus == G, f"Z{n} k={k}: p+ is not the Gauss sum")
            expect(G == K.scale(legendre(k, n), g1), f"Z{n} k={k}: G(k) != (k/n) g_n")
            if n == 3:
                expect(central_charge_mod4(rb) == 2, f"Z3 k={k}: c mod 4")
            else:
                expect(central_charge_mod4(rb) == CYCLIC_MOD8[n][k] % 4, "mod 4")
                expect(verify_central_claim(rb, CYCLIC_MOD8[n][k], D) == CYCLIC_MOD8[n][k], f"Z{n} k={k}")
        out.append(f"Z{n}")
    return ("p+ = G(k) = (k/n) g_n for Z3, Z5, Z7; Z3 c = 2 mod 4; Z5 c = 0, 4, 4, 0 and Z7 "
            "c = 2, 2, 6, 2, 6, 6 mod 8 (D certified positive)")


def check_indicators():
    rbs = ribbons()
    for name, want in INDICATORS.items():
        rb = rbs[name]
        b = [bantay(rb, a) for a in range(rb.r)]
        f = [fs_from_f(rb, a) for a in range(rb.r)]
        expect(b == want and f == want, f"{name}: Bantay {b}, F {f}")
    for name, rb in rbs.items():
        expect([bantay(rb, a) for a in range(rb.r)] == [fs_from_f(rb, a) for a in range(rb.r)], name)
    return f"F-route and Bantay agree on {len(rbs)} fixtures; {INDICATORS}"


# ---------------------------------------------------------------- catalog
def su3_level2():
    """Declared product Fib x Z3; label order (0,0),(1,0),(0,1),(2,0),(0,2),(1,1)."""
    lab = {0: (0, 0), 1: (1, 1), 2: (1, 2), 3: (0, 2), 4: (0, 1), 5: (1, 0)}  # (tau?, triality)
    fib = _fp.fibonacci_table()
    n = [0] * 216
    for a in range(6):
        for b in range(6):
            for c in range(6):
                (fa, za), (fb, zb), (fc, zc) = lab[a], lab[b], lab[c]
                if (za + zb) % 3 == zc:
                    n[(a * 6 + b) * 6 + c] = fib.at(fa, fb, fc)
    return Table(6, n), lab


def check_catalog():
    rbs = ribbons()
    K = rbs["ising"].K
    expect(rbs["ising"].d2 == K.of(4) and rbs["semion"].d2 == rbs["semion"].K.of(2)
           and rbs["toric_code"].d2 == rbs["toric_code"].K.of(4), "D^2 totals")
    for n in (2, 3, 4):
        cat, dims, _ = _guard(_fp.pointed_model, [n, n], [[0, 1], [0, 0]], n)
        rb = ribbon_of(cat, dims, f"D(Z{n})")
        expect(rb.r == n * n, f"D(Z{n}) rank")
        modular_defects(rb)
    par = lambda rb: [0 if t == rb.K.of(1) else 1 for t in rb.twists]
    expect(par(rbs["toric_code"]) == [0, 0, 0, 1] and par(rbs["three_fermion"]) == [0, 1, 1, 1], "parities")
    T, lab = su3_level2()
    expect(_fp.first_defect(T) is None, "SU(3)_2 ring laws")
    K10 = Cyc(10)
    phi = K10.add(K10.zeta(1), K10.zeta(9))
    dims = [phi if lab[a][0] else k_one(K10) for a in range(6)]
    for a in range(6):
        for b in range(6):
            s = K10.zero()
            for c in T.fuse(a, b):
                s = K10.add(s, K10.scale(T.at(a, b, c), dims[c]))
            expect(K10.mul(dims[a], dims[b]) == s, "SU(3)_2 dims not a character")
    expect(T.fuse(1, 1) == [2, 3], "(1,0)(1,0) = (0,1) + (2,0)")
    expect(K10.mul(dims[1], dims[1]) == K10.add(dims[2], dims[3]) == K10.add(k_one(K10), phi), "d^2 = 1 + phi")
    expect(real_sign(K, rbs["ising_other"].dims[1]) == -1 and real_sign(K, rbs["ising"].dims[1]) == 1,
           "Ising d_s signs")
    return ("D^2: Ising 4, semion 2, Z2xZ2 4; D(Z_n) rank 4, 9, 16 and modular; parities toric "
            "[0,0,0,1], three-fermion [0,1,1,1]; SU(3)_2 d_(1,0)^2 = d_(0,1) + d_(2,0) = 1 + phi; "
            "Ising d_s = -sqrt 2 certified negative (not Frobenius-Perron)")


# ================================================================ SU(2)_k Racah gauge
MAX_LEVEL = 6


class SU2Level:
    def __init__(self, k, K=None):
        if type(k) is not int or not 1 <= k <= MAX_LEVEL:
            raise Refusal(f"level {k!r} outside 1..{MAX_LEVEL}")
        self.k = k
        K = K or Cyc(8 * (k + 2))
        _guard(_fp.require_root, K, 8 * (k + 2))
        self.K = K
        q = zeta(K, 2 * (k + 2), 1)
        d = [k_one(K), K.add(q, k_inv(K, q))]
        for a in range(2, k + 1):
            d.append(K.sub(K.mul(d[1], d[a - 1]), d[a - 2]))
        self.d = d
        fac = [k_one(K)]
        for i in range(k + 1):
            fac.append(K.mul(fac[i], d[i]))
        self.fac = fac
        self.fac_inv = [k_inv(K, x) for x in fac]
        self.T = _fp.su2_table(k)
        self.cat = Category(K, self.T, self.associator, self.braiding)

    def tri2(self, a, b, c):
        h, K = (a + b + c) // 2, self.K
        return K.mul(K.mul(K.mul(self.fac[h - a], self.fac[h - b]), self.fac[h - c]), self.fac_inv[h + 1])

    def associator(self, labels, e, f):
        K, k, fac, fi = self.K, self.k, self.fac, self.fac_inv
        a, b, c, d = labels
        lower = [(a + b + e) // 2, (e + c + d) // 2, (b + c + f) // 2, (a + f + d) // 2]
        upper = [(a + b + c + d) // 2, (a + c + e + f) // 2, (b + d + e + f) // 2]
        s = K.zero()
        for z in range(max(lower), min(upper + [k]) + 1):
            term = fac[z + 1]
            for v in lower:
                term = K.mul(term, fi[z - v])
            for v in upper:
                term = K.mul(term, fi[v - z])
            s = K.add(s, term) if z % 2 == 0 else K.sub(s, term)
        v = K.mul(K.mul(self.d[e], self.tri2(a, b, e)), K.mul(self.tri2(e, c, d), s))
        return v if ((a + b + c + d) // 2) % 2 == 0 else k_neg(K, v)

    def braiding(self, v):
        a, b, c = v
        x = self.K.zeta((c * (c + 2) - a * (a + 2) - b * (b + 2)) % self.K.n)
        return x if ((a + b - c) // 2) % 2 == 0 else k_neg(self.K, x)

    def weights(self, labels):
        K = self.K
        a, b, c, d = labels
        rows, cols, _ = self.cat.blocks[labels]
        gl = [k_inv(K, K.mul(K.mul(self.d[e], self.d[d]), K.mul(self.tri2(a, b, e), self.tri2(e, c, d)))) for e in rows]
        gr = [k_inv(K, K.mul(K.mul(self.d[f], self.d[d]), K.mul(self.tri2(b, c, f), self.tri2(a, f, d)))) for f in cols]
        return gl, gr


def weighted_unitarity_defects(L):
    K = L.K
    out = []
    for labels, (rows, cols, m) in L.cat.blocks.items():
        gl, gr = L.weights(labels)
        G = [[gl[i] if i == j else K.zero() for j in range(len(rows))] for i in range(len(rows))]
        lhs = mmul(K, adjoint(K, m), mmul(K, G, m))
        rhs = [[gr[i] if i == j else K.zero() for j in range(len(cols))] for i in range(len(cols))]
        if lhs != rhs:
            out.append(labels)
    return out


def check_su2_level(slow=False):
    done = []
    for k in range(1, (MAX_LEVEL if slow else 4) + 1):
        L = SU2Level(k)
        cat, K = L.cat, L.K
        expect(not cat.singular and _fp.unit_defects(cat) == [], f"k={k}: unit or singular")
        expect(_fp.pentagon_defects(cat) == [], f"k={k}: pentagon")
        for form in ("direct", "mirror"):
            expect(_fp.hexagon_defects(cat, form) == [], f"k={k}: {form} hexagon")
        expect(weighted_unitarity_defects(L) == [], f"k={k}: weighted unitarity")
        rb = ribbon_of(cat, L.d, f"su2_{k}")
        expect(rb.twists == [zeta(K, 4 * (k + 2), a * (a + 2)) for a in range(k + 1)], f"k={k}: twists")
        modular_defects(rb)
        expect(central_charge_mod4(rb) == Fraction(3 * k, k + 2) % 4, f"k={k}: c")
        done.append(k)
    T3 = _fp.su2_table(3)
    expect(T3.fuse(2, 2) == [0, 2] and T3.fuse(0, 2) == [2], "level 3 Fibonacci subcategory")
    return f"SU(2)_k for k = {done}: pentagon, hexagons, weighted unitarity, twists, modular, c = 3k/(k+2) mod 4"


def qphi_pair(K, x, phi):
    """(a, b) rational with x = a + b phi, or Refusal."""
    one = k_one(K)
    for i in range(K.deg):
        for j in range(i + 1, K.deg):
            det = one[i] * phi[j] - one[j] * phi[i]
            if det:
                a = Fraction(x[i] * phi[j] - x[j] * phi[i], det)
                b = Fraction(one[i] * x[j] - one[j] * x[i], det)
                if K.add(K.scale(a, one), K.scale(b, phi)) == x:
                    return a, b
                raise Refusal("not in Q(phi)")
    raise Refusal("degenerate basis")


def check_fibonacci_racah():
    L = SU2Level(3)
    K = L.K
    phi = L.d[2]
    expect(K.mul(phi, K.sub(phi, k_one(K))) == k_one(K), "phi (phi - 1) = 1")
    rows, cols, F = L.cat.blocks[(2, 2, 2, 2)]
    idx = [rows.index(0), rows.index(2)]
    jdx = [cols.index(0), cols.index(2)]
    F = [[F[i][j] for j in jdx] for i in idx]
    expect(all(K.conj(x) == x for row in F for x in row), "F not real")
    pairs = [[qphi_pair(K, x, phi) for x in row] for row in F]
    FtF = mmul(K, transpose(F), F)
    expect(FtF[0][0] != k_one(K) and not k_is_zero(FtF[0][1]) and F[0][1] != F[1][0], "Euclidean form")
    gl, gr = L.weights((2, 2, 2, 2))
    gl = [gl[i] for i in idx]
    gr = [gr[j] for j in jdx]
    expect(gl == gr, "left and right weights differ")
    G = [[gl[0], K.zero()], [K.zero(), gl[1]]]
    expect(mmul(K, transpose(F), mmul(K, G, F)) == G, "F^T G F != G")
    det = K.sub(K.mul(F[0][0], F[1][1]), K.mul(F[0][1], F[1][0]))
    expect(det == K.of(-1), "det F")
    return f"level-3 F on {{0,2}} in Q(phi) pairs {pairs}: not Euclidean-orthonormal, F^T G F = G, det -1"


# ---------------------------------------------------------------- level-2 q-Racah
def check_su2_level2_racah():
    F = _fp.tv_table()
    L = range(3)
    zero = _fp.s2(0)
    sectors = blocks = 0
    for a, b, c, d in itertools.product(L, L, L, L):
        sectors += 1
        rows = [e for e in L if _fp.tv_admissible(a, b, e) and _fp.tv_admissible(e, c, d)]
        if not rows:
            continue
        blocks += 1
        for e in rows:
            for e2 in rows:
                s = zero
                for f in L:
                    s = _fp.s2add(s, _fp.s2mul(F[(a, b, c, d, e, f)], F[(a, b, c, d, e2, f)]))
                expect(s == _fp.s2(1 if e == e2 else 0), f"orthogonality {(a, b, c, d, e, e2)}")
    factor, pref = _fp.six_j_radical(0, 1, 1, 1, 0, 0)
    sq = _fp.s2mul(_fp.s2mul(factor, factor), pref)
    expect(sq == (Fraction(0), Fraction(1, 2)), f"raw 6j squared {sq}")
    try:
        _fp.s2sqrt(sq)
        raise CheckFailure("sqrt(2)/2 has a square root in Q(sqrt 2)")
    except _fp.Refusal:
        pass
    expect(_fp.ising_f(0, 1, 1, 0, 1, 0) == _fp.s2(1), "F^{011}_0[1,0]")
    return f"{sectors} sectors, {blocks} nonempty blocks orthogonal; raw {{0 1 1; 1 0 0}}^2 = sqrt(2)/2 has no root in Q(sqrt 2), F^{{011}}_0[1,0] = 1"


# ================================================================ classical 6j
FACT = [1]
for _i in range(1, 40):
    FACT.append(FACT[-1] * _i)


def tri(a, b, c):
    return a + b >= c and a + c >= b and b + c >= a and (a + b + c) % 2 == 0


def adm6(a, b, c, d, e, f):
    return tri(a, b, c) and tri(a, e, f) and tri(d, b, f) and tri(d, e, c)


def delta2(a, b, c):
    return Fraction(FACT[(a + b - c) // 2] * FACT[(a + c - b) // 2] * FACT[(b + c - a) // 2],
                    FACT[(a + b + c) // 2 + 1])


def racah_s(a, b, c, d, e, f):
    if not adm6(a, b, c, d, e, f):
        return Fraction(0)
    t = [(a + b + c) // 2, (a + e + f) // 2, (d + b + f) // 2, (d + e + c) // 2]
    u = [(a + b + d + e) // 2, (a + c + d + f) // 2, (b + c + e + f) // 2]
    s = Fraction(0)
    for z in range(max(t), min(u) + 1):
        den = 1
        for v in t:
            den *= FACT[z - v]
        for v in u:
            den *= FACT[v - z]
        s += Fraction((-1) ** z * FACT[z + 1], den)
    return s


def faces(a, b, c, d, e, f):
    return sorted(tuple(sorted(x)) for x in ((a, b, c), (a, e, f), (d, b, f), (d, e, c)))


class Root:
    """A rational times sqrt(prod of Delta^2 over a face multiset); equal faces pair to a rational."""

    def __init__(self, q, fs):
        q, rest = Fraction(q), []
        for x in sorted(fs):
            if rest and rest[-1] == x:
                rest.pop()
                q *= delta2(*x)
            else:
                rest.append(x)
        self.q, self.faces = q, rest

    def __mul__(self, other):
        return Root(self.q * other.q, self.faces + other.faces)


def six_j(a, b, c, d, e, f):
    return Root(racah_s(a, b, c, d, e, f), faces(a, b, c, d, e, f))


GENS = [lambda a, b, c, d, e, f: (b, a, c, e, d, f), lambda a, b, c, d, e, f: (a, c, b, d, f, e),
        lambda a, b, c, d, e, f: (d, e, c, a, b, f), lambda a, b, c, d, e, f: (a, e, f, d, b, c)]


def admissible6(m):
    R = range(m + 1)
    return [(a, b, c, d, e, f) for a in R for b in R for c in R if tri(a, b, c) for d in R
            for e in R if tri(d, e, c) for f in R if tri(a, e, f) and tri(d, b, f)]


def symmetry_group():
    """Closure of the four generators acting on positions 0..5."""
    ident = (0, 1, 2, 3, 4, 5)
    gens = [g(*ident) for g in GENS]
    seen, frontier = {ident}, [ident]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = tuple(x[i] for i in g)
            if y not in seen:
                seen.add(y)
                frontier.append(y)
    return sorted(seen)


def ortho_tuples(m):
    R = range(m + 1)
    out = []
    for a in R:
        for b in R:
            for c in R:
                for d in R:
                    lo, hi = max(abs(a - b), abs(c - d)), min(a + b, c + d)
                    if not (hi <= m and (a + b + c + d) % 2 == 0 and lo <= hi):
                        continue
                    ys = [y for y in R if tri(a, d, y) and tri(c, b, y)]
                    out += [(a, b, c, d, y, yp) for y in ys for yp in ys]
    return out


def ortho_holds(m, a, b, c, d, y, yp):
    total = None
    for x in range(m + 1):
        if not (tri(a, b, x) and tri(d, c, x)):
            continue
        t = Root(x + 1, []) * Root(y + 1, []) * six_j(a, b, x, c, d, y) * six_j(a, b, x, c, d, yp)
        if total is None:
            total = t
        else:
            if t.q and total.q and t.faces != total.faces:
                raise CheckFailure("orthogonality terms with different root factors")
            total = Root(total.q + t.q, total.faces or t.faces)
    want = 1 if y == yp else 0
    if total is None:
        return want == 0
    return total.q == want and (not total.faces or want == 0)


def be_tuples(m):
    R = range(m + 1)
    out = []
    for p in R:
        for q in R:
            for r in R:
                if not tri(p, q, r):
                    continue
                for e in R:
                    for a in R:
                        if not tri(e, a, r):
                            continue
                        for d in R:
                            if not (tri(p, a, d) and tri(e, q, d)):
                                continue
                            for f in R:
                                for b in R:
                                    if not tri(f, b, r):
                                        continue
                                    for c in R:
                                        if (tri(p, b, c) and tri(f, q, c) and min(a + b, c + d, e + f) <= m
                                                and (a + b + c + d) % 2 == 0 and (c + d + e + f) % 2 == 0):
                                            out.append((a, b, c, d, e, f, p, q, r))
    return out


def be_holds(m, a, b, c, d, e, f, p, q, r):
    lhs_q, lhs_faces = Fraction(0), None
    for x in range(m + 1):
        if not (tri(a, b, x) and tri(c, d, x) and tri(e, f, x)):
            continue
        sgn = -1 if ((a + b + c + d + e + f + p + q + r + x) // 2) % 2 else 1
        t = six_j(a, b, x, c, d, p) * six_j(c, d, x, e, f, q) * six_j(e, f, x, b, a, r)
        if t.q == 0:
            continue
        if lhs_faces is not None and t.faces != lhs_faces:
            raise CheckFailure("Biedenharn-Elliott terms with different root factors")
        lhs_faces = t.faces
        lhs_q += sgn * (x + 1) * t.q
    rhs = six_j(p, q, r, e, a, d) * six_j(p, q, r, f, b, c)
    if lhs_q == 0 or rhs.q == 0:
        return lhs_q == rhs.q
    return lhs_q == rhs.q and lhs_faces == rhs.faces


BE_INSTANCES = [(2, 2, 2, 2, 2, 2, 2, 2, 2), (3, 3, 3, 3, 3, 3, 2, 2, 2), (4, 2, 3, 3, 2, 4, 3, 3, 2),
                (6, 0, 6, 0, 6, 0, 6, 6, 6)]


def check_classical_6j():
    tuples = admissible6(6)
    expect(len(tuples) == 3418, f"{len(tuples)} admissible tuples")
    group = symmetry_group()
    expect(len(group) == 24, f"symmetry group of order {len(group)}")
    for t in tuples:
        s, fs = racah_s(*t), faces(*t)
        for g in group:
            u = tuple(t[i] for i in g)
            expect(adm6(*u) and racah_s(*u) == s and faces(*u) == fs, f"symmetry at {t}, {g}")
    ot = ortho_tuples(6)
    expect(len(ot) == 1928, f"{len(ot)} orthogonality tuples")
    for t in ot:
        expect(ortho_holds(6, *t), f"orthogonality at {t}")
    bt = be_tuples(3)
    for t in bt:
        expect(be_holds(3, *t), f"Biedenharn-Elliott at {t}")
    for t in BE_INSTANCES:
        expect(be_holds(6, *t), f"Biedenharn-Elliott at {t}")
    nontrivial = sum(1 for t in bt if six_j(t[6], t[7], t[8], t[4], t[0], t[3]).q != 0)
    return (f"3418 tuples, invariant under all 24 symmetries; orthogonality on 1928; "
            f"Biedenharn-Elliott on {len(bt)} tuples with twice-spins <= 3 ({nontrivial} with a nonzero "
            f"right-side factor) and 4 instances up to 6")


# ================================================================ Ising braid image
def _m2(K, rows):
    return [[x if isinstance(x, tuple) else K.of(x) for x in row] for row in rows]


def ising_generators():
    cat, dims, data = _fp.ising_model()
    K = cat.K
    rows, cols, F = cat.blocks[(1, 1, 1, 1)]
    expect(rows == [0, 2] and cols == [0, 2], "Ising F block channels")
    Rd = [[cat.R[(1, 1, 0)], K.zero()], [K.zero(), cat.R[(1, 1, 2)]]]
    s1 = Rd
    Finv = _fp.mat_inv(K, F)
    s2 = mmul(K, mmul(K, F, Rd), Finv)
    return K, [s1, s2, s1], data


def gates(K):
    z = lambda k: zeta(K, 16, k)
    inv = k_inv(K, K.add(zeta(K, 8, 1), zeta(K, 8, -1)))
    S = _m2(K, [[1, 0], [0, z(4)]])
    H = [[inv, inv], [inv, k_neg(K, inv)]]
    X = _m2(K, [[0, 1], [1, 0]])
    Tg = _m2(K, [[1, 0], [0, z(2)]])
    return S, H, X, Tg


def kron(K, A, B):
    return [[K.mul(A[i // len(B)][j // len(B[0])], B[i % len(B)][j % len(B[0])])
             for j in range(len(A[0]) * len(B[0]))] for i in range(len(A) * len(B))]


def majorana_witness(K):
    z = lambda k: zeta(K, 16, k)
    I2 = _m2(K, [[1, 0], [0, 1]])
    X = _m2(K, [[0, 1], [1, 0]])
    Y = [[K.zero(), k_neg(K, z(4))], [z(4), K.zero()]]
    Z = _m2(K, [[1, 0], [0, -1]])
    gam = [kron(K, X, I2), kron(K, Y, I2), kron(K, Z, X), kron(K, Z, Y)]
    for i in range(4):
        for j in range(4):
            ac = [[K.add(x, y) for x, y in zip(r1, r2)] for r1, r2 in zip(mmul(K, gam[i], gam[j]), mmul(K, gam[j], gam[i]))]
            expect(ac == scalar_mat(K, 4, K.of(2 if i == j else 0)), f"Clifford relation {i}{j}")
    inv = k_inv(K, K.add(zeta(K, 8, 1), zeta(K, 8, -1)))
    I4 = scalar_mat(K, 4, k_one(K))
    par = kron(K, Z, Z)
    out = []
    for i in range(3):
        P = mmul(K, gam[i], gam[i + 1])
        B = mscale(K, inv, [[K.sub(x, y) for x, y in zip(r1, r2)] for r1, r2 in zip(I4, P)])
        expect(mmul(K, B, par) == mmul(K, par, B), "braid operator leaves the even sector")
        out.append(mscale(K, z(1), [[B[r][c] for c in (0, 3)] for r in (0, 3)]))
    return out


def mkey(M):
    return tuple(tuple(row) for row in M)


def projective_key(K, M):
    flat = [x for row in M for x in row]
    piv = next(x for x in flat if not k_is_zero(x))
    inv = k_inv(K, piv)
    return tuple(K.mul(inv, x) for x in flat)


def closure(K, gens, bound, projective=False):
    """Builder: breadth-first closure; returns (elements, words) or Refusal above the bound."""
    one = scalar_mat(K, len(gens[0]), k_one(K))
    key = (lambda M: projective_key(K, M)) if projective else mkey
    elems, words, seen = [one], [()], {key(one)}
    i = 0
    while i < len(elems):
        for g, G in enumerate(gens):
            M = mmul(K, elems[i], G)
            k = key(M)
            if k not in seen:
                if len(elems) >= bound:
                    raise Refusal(f"closure exceeds the bound {bound}")
                seen.add(k)
                elems.append(M)
                words.append(words[i] + (g,))
        i += 1
    return elems, words


def verify_closure(K, gens, elems, words, projective=False):
    """Checker: the unit is listed, the list is closed under right multiplication by every
    generator (up to scalars when projective), elements are distinct, and each listed word
    evaluates to its element."""
    key = (lambda M: projective_key(K, M)) if projective else mkey
    keys = [key(M) for M in elems]
    if len(set(keys)) != len(keys):
        raise Refusal("repeated element")
    ks = set(keys)
    if key(scalar_mat(K, len(gens[0]), k_one(K))) not in ks:
        raise Refusal("unit missing")
    for M in elems:
        for G in gens:
            if key(mmul(K, M, G)) not in ks:
                raise Refusal("list not closed under a generator")
    for M, w in zip(elems, words):
        P = scalar_mat(K, len(gens[0]), k_one(K))
        for g in w:
            P = mmul(K, P, gens[g])
        if key(P) != key(M):
            raise Refusal("word does not evaluate to its element")
    return len(elems)


def check_ising_braid():
    K, gens, data = ising_generators()
    S, H, X, Tg = gates(K)
    ph = zeta(K, 16, -1)
    HSH = mmul(K, mmul(K, H, S), H)
    expect(gens[0] == mscale(K, ph, S) and gens[1] == mscale(K, ph, HSH) and gens[2] == gens[0], "generators")
    s1, s2 = gens[0], gens[1]
    expect(mmul(K, mmul(K, s1, s2), s1) == mmul(K, mmul(K, s2, s1), s2), "braid relation")
    expect(mmul(K, s1, s1) != scalar_mat(K, 2, k_one(K)), "sigma_1^2 = 1")
    w = mmul(K, mmul(K, s1, s2), gens[2])
    tw = scalar_mat(K, 2, k_one(K))
    for _ in range(4):
        tw = mmul(K, tw, w)
    expect(tw == scalar_mat(K, 2, zeta(K, 16, -4)), "full twist")
    expect(majorana_witness(K) == gens, "Majorana witness")
    full, fw = closure(K, gens, 1000)
    proj, pw = closure(K, gens, 1000, projective=True)
    expect(verify_closure(K, gens, full, fw) == 192 and verify_closure(K, gens, proj, pw, True) == 24, "orders")
    pk = {projective_key(K, M) for M in proj}
    expect(all(projective_key(K, M) in pk for M in (S, H, X)) and projective_key(K, Tg) not in pk, "membership")
    scalars = [M for M in full if M[0][1] == K.zero() and M[1][0] == K.zero() and M[0][0] == M[1][1]]
    expect(sorted(root_angle(K, M[0][0]) for M in scalars) == [Fraction(j, 8) for j in range(8)], "scalars")
    return ("generators from F and R = zeta^-1 S, zeta^-1 HSH, zeta^-1 S (and the Majorana witness); braid "
            "relation, full twist zeta^-4; closure 192 (scalars the 8th roots of unity), 24 projectively, "
            "contains S, H, X, not T; closure lists re-verified")


# ================================================================ finite groups
class Group:
    """A checked Cayley table on 0..n-1."""

    def __init__(self, table, check_assoc=True, name=""):
        n = len(table)
        if n == 0:
            raise Refusal("empty table")
        for i, row in enumerate(table):
            if len(row) != n:
                raise Refusal(f"row {i} has the wrong length")
            for x in row:
                if type(x) is not int or not 0 <= x < n:
                    raise Refusal(f"entry {x!r} out of range")
        e = next((a for a in range(n) if all(table[a][x] == x and table[x][a] == x for x in range(n))), None)
        if e is None:
            raise Refusal("no two-sided identity")
        for a in range(n):
            if sorted(table[a]) != list(range(n)) or sorted(table[x][a] for x in range(n)) != list(range(n)):
                raise Refusal(f"element {a} has no inverse (row or column not a permutation)")
        if check_assoc:
            for a in range(n):
                for b in range(n):
                    ab = table[a][b]
                    for c in range(n):
                        if table[ab][c] != table[a][table[b][c]]:
                            raise Refusal(f"not associative at {(a, b, c)}")
        self.t, self.n, self.e, self.name = table, n, e, name
        self.inv = [table[a].index(e) for a in range(n)]

    def mul(self, a, b):
        return self.t[a][b]

    def comm(self, a, b):
        return self.t[self.t[a][b]][self.t[self.inv[a]][self.inv[b]]]

    def classes(self):
        seen, out = set(), []
        for a in range(self.n):
            if a in seen:
                continue
            c = sorted({self.t[self.t[g][a]][self.inv[g]] for g in range(self.n)})
            seen |= set(c)
            out.append(c)
        return out

    def commuting_pairs(self):
        return sum(1 for a in range(self.n) for b in range(self.n) if self.t[a][b] == self.t[b][a])

    def centre(self):
        return [a for a in range(self.n) if all(self.t[a][b] == self.t[b][a] for b in range(self.n))]

    def generated(self, gens):
        S, frontier = {self.e}, [self.e]
        while frontier:
            x = frontier.pop()
            for g in gens:
                y = self.t[x][g]
                if y not in S:
                    S.add(y)
                    frontier.append(y)
        return sorted(S)

    def derived(self):
        return self.generated(sorted({self.comm(a, b) for a in range(self.n) for b in range(self.n)}))

    def is_subgroup(self, H):
        Hs = set(H)
        return self.e in Hs and all(self.inv[a] in Hs and all(self.t[a][b] in Hs for b in Hs) for a in Hs)

    def quotient(self, N):
        if not self.is_subgroup(N):
            raise Refusal("not a subgroup")
        Ns = set(N)
        if not all(self.t[self.t[g][h]][self.inv[g]] in Ns for g in range(self.n) for h in Ns):
            raise Refusal("not normal")
        cos, where = [], {}
        for a in range(self.n):
            if a in where:
                continue
            c = sorted({self.t[a][h] for h in N})
            for x in c:
                where[x] = len(cos)
            cos.append(c)
        return Group([[where[self.t[c1[0]][c2[0]]] for c2 in cos] for c1 in cos], name=self.name + "/N")

    def order(self, a):
        k, x = 1, a
        while x != self.e:
            x, k = self.t[x][a], k + 1
        return k

    def order_census(self):
        out = {}
        for a in range(self.n):
            out[self.order(a)] = out.get(self.order(a), 0) + 1
        return out


def from_operation(elems, mul, name, check_assoc=False):
    idx = {x: i for i, x in enumerate(elems)}
    if len(idx) != len(elems):
        raise Refusal("repeated element")
    table = []
    for x in elems:
        row = []
        for y in elems:
            z = mul(x, y)
            if z not in idx:
                raise Refusal("not closed")
            row.append(idx[z])
        table.append(row)
    return Group(table, check_assoc, name)


def compose(a, b):
    return tuple(a[b[i]] for i in range(len(a)))


def parity(p):
    s, seen = 0, set()
    for i in range(len(p)):
        if i in seen:
            continue
        j, L = i, 0
        while j not in seen:
            seen.add(j)
            j, L = p[j], L + 1
        s += L - 1
    return s % 2


def gen_perms(gens, n):
    one = tuple(range(n))
    S, frontier = {one}, [one]
    while frontier:
        x = frontier.pop()
        for g in gens:
            y = compose(x, g)
            if y not in S:
                S.add(y)
                frontier.append(y)
    return sorted(S)


def sym(n):
    return from_operation(sorted(itertools.permutations(range(n))), compose, f"S{n}", n <= 4)


def alt(n):
    return from_operation([p for p in sorted(itertools.permutations(range(n))) if parity(p) == 0], compose,
                          f"A{n}", n <= 4)


def dihedral(n):
    rot = tuple((i + 1) % n for i in range(n))
    ref = tuple((-i) % n for i in range(n))
    return from_operation(gen_perms([rot, ref], n), compose, f"D{n}", True)


def cyclic(n):
    return Group([[(a + b) % n for b in range(n)] for a in range(n)], name=f"C{n}")


QBASIS = {(0, 0): (1, 0), (0, 1): (1, 1), (0, 2): (1, 2), (0, 3): (1, 3), (1, 0): (1, 1), (1, 1): (-1, 0),
          (1, 2): (1, 3), (1, 3): (-1, 2), (2, 0): (1, 2), (2, 1): (-1, 3), (2, 2): (-1, 0), (2, 3): (1, 1),
          (3, 0): (1, 3), (3, 1): (1, 2), (3, 2): (-1, 1), (3, 3): (-1, 0)}


def q8():
    """Element 2 b + s is (-1)^s times the unit b of (1, i, j, k): the table of the Lean module."""
    def mul(x, y):
        s, c = QBASIS[(x // 2, y // 2)]
        sign = (x % 2 + y % 2 + (1 if s < 0 else 0)) % 2
        return 2 * c + sign
    return Group([[mul(x, y) for y in range(8)] for x in range(8)], name="Q8")


def sl2(p):
    els = [(a, b, c, d) for a in range(p) for b in range(p) for c in range(p) for d in range(p)
           if (a * d - b * c) % p == 1]
    mul = lambda x, y: ((x[0] * y[0] + x[1] * y[2]) % p, (x[0] * y[1] + x[1] * y[3]) % p,
                        (x[2] * y[0] + x[3] * y[2]) % p, (x[2] * y[1] + x[3] * y[3]) % p)
    return from_operation(els, mul, f"SL(2,{p})")


def groups():
    return {"S3": sym(3), "S4": sym(4), "A4": alt(4), "D4": dihedral(4), "D5": dihedral(5), "C6": cyclic(6),
            "A5": alt(5), "Q8": q8(), "SL(2,3)": sl2(3), "SL(2,5)": sl2(5)}


LATIN5 = [[0, 1, 2, 3, 4], [1, 0, 3, 4, 2], [2, 4, 0, 1, 3], [3, 2, 4, 0, 1], [4, 3, 1, 2, 0]]


def check_groups():
    G = groups()
    for name, g in G.items():
        expect(g.commuting_pairs() == g.n * len(g.classes()), f"{name}: commuting pairs")
    q = G["Q8"]
    expect(q.commuting_pairs() == 40 and Fraction(len(q.classes()), q.n) == Fraction(5, 8), "Q8")
    expect(Fraction(len(G["S3"].classes()), 6) == Fraction(1, 2), "S3 probability")
    ce = lambda g: (len(g.centre()), sorted(len(c) for c in g.classes() if len(c) > 1))
    expect(ce(G["S4"]) == (1, [3, 6, 6, 8]) and ce(G["Q8"]) == (2, [2, 2, 2]) == ce(G["D4"]), "class equations")
    for g in G.values():
        z, rest = ce(g)
        expect(z + sum(rest) == g.n, f"{g.name}: class equation")
    der = {name: (len(G[name].derived()), G[name].n // len(G[name].derived()))
           for name in ("S3", "S4", "A4", "A5", "D4", "Q8", "C6")}
    expect(der == {"S3": (3, 2), "S4": (12, 2), "A4": (4, 3), "A5": (60, 1), "D4": (2, 4), "Q8": (2, 4),
                   "C6": (1, 6)}, f"derived subgroups {der}")
    s4 = G["S4"]
    perms = sorted(itertools.permutations(range(4)))
    v4 = [i for i, p in enumerate(perms) if p == (0, 1, 2, 3) or (s4.order(i) == 2 and all(p[x] != x for x in range(4)))]
    expect(len(v4) == 4, "V4")
    Qt = s4.quotient(v4)
    expect(Qt.n == 6 and Qt.order_census() == G["S3"].order_census() and Qt.commuting_pairs() != 36, "S4/V4")
    a4 = [i for i, p in enumerate(perms) if parity(p) == 0]
    expect(s4.quotient(a4).n == 2 and sorted(s4.derived()) == a4, "S4/A4 and derived = A4")
    return (f"{len(G)} tables; commuting pairs = |G| k(G) on all; Q8 40, 5/8; class equations; derived "
            f"subgroups {der}; S4/V4 of order 6 with the S3 order census")


# ---------------------------------------------------------------- surface counts
DEGREES = {"Q8": [1, 1, 1, 1, 2], "S3": [1, 1, 2], "D4": [1, 1, 1, 1, 2], "D5": [1, 1, 2, 2],
           "C6": [1] * 6, "A4": [1, 1, 1, 3], "S4": [1, 1, 2, 3, 3], "A5": [1, 3, 3, 4, 5],
           "SL(2,3)": [1, 1, 1, 2, 2, 2, 3], "SL(2,5)": [1, 2, 2, 3, 3, 4, 4, 5, 6]}


def verify_degrees(g, degrees):
    if any(type(d) is not int or d < 1 for d in degrees):
        raise Refusal("degree is not a positive int")
    if sum(d * d for d in degrees) != g.n:
        raise Refusal(f"{g.name}: sum of squared degrees {sum(d * d for d in degrees)} != {g.n}")
    if len(degrees) != len(g.classes()):
        raise Refusal(f"{g.name}: {len(degrees)} degrees but {len(g.classes())} classes")
    if degrees.count(1) != g.n // len(g.derived()):
        raise Refusal(f"{g.name}: linear characters do not match the abelianisation")
    return True


def commutator_distribution(g):
    c = [0] * g.n
    for a in range(g.n):
        for b in range(g.n):
            c[g.comm(a, b)] += 1
    return c


def surface_counts(g, gmax):
    """Builder: N_g by convolution of the commutator distribution."""
    c = commutator_distribution(g)
    f = list(c)
    out = [f[g.e]]
    for _ in range(gmax - 1):
        h = [0] * g.n
        for y in range(g.n):
            if f[y]:
                for z in range(g.n):
                    if c[z]:
                        h[g.t[y][z]] += f[y] * c[z]
        f = h
        out.append(f[g.e])
    return out


def mednykh(g, degrees, genus):
    return g.n ** (2 * genus - 1) * sum(Fraction(1, d ** (2 * genus - 2)) for d in degrees)


def brute_genus_two(g):
    """Checker: all 4-tuples, independent of the convolution."""
    n, t, e = g.n, g.t, g.e
    comm = [[g.comm(a, b) for b in range(n)] for a in range(n)]
    inv_of = g.inv
    count = 0
    for a in range(n):
        for b in range(n):
            need = inv_of[comm[a][b]]
            for c in range(n):
                row = comm[c]
                count += sum(1 for d in range(n) if row[d] == need)
    return count


def verify_surface_claim(g, genus, claimed):
    if genus != 2:
        raise Refusal("only genus 2 claims are re-verified by brute force")
    actual = brute_genus_two(g)
    if claimed != actual:
        raise Refusal(f"{g.name}: claimed N_2 = {claimed}, brute force {actual}")
    return actual


def check_mednykh():
    G = groups()
    rep = {}
    for name, g in G.items():
        verify_degrees(g, DEGREES[name])
        gmax = 3 if g.n <= 24 else 2
        counts = surface_counts(g, gmax)
        for genus, n in enumerate(counts, 1):
            expect(Fraction(n) == mednykh(g, DEGREES[name], genus), f"{name} g={genus}: {n}")
        rep[name] = counts
    q = G["Q8"]
    dist = commutator_distribution(q)
    expect(dist[0] == 40 and dist[1] == 24 and sum(dist[2:]) == 0, "Q8 commutator census")
    expect(rep["Q8"][:2] == [40, 2176] and rep["S3"][:2] == [18, 486] and rep["SL(2,5)"] == [1080, 3309120], f"{rep}")
    for name in ("Q8", "S3", "D4"):
        expect(verify_surface_claim(G[name], 2, rep[name][1]) == rep[name][1], name)
    return f"N_g by convolution equals the character side for every group: {rep}; Q8, S3, D4 at g = 2 by brute force"


# ================================================================ cases
def _valid_cases(slow=False):
    return [("modular", check_modular), ("gauge", check_gauge), ("cyclic_pointed", check_cyclic_pointed),
            ("indicators", check_indicators), ("catalog", check_catalog),
            ("su2_level", lambda: check_su2_level(slow)), ("fibonacci_racah", check_fibonacci_racah),
            ("su2_level2_racah", check_su2_level2_racah), ("classical_6j", check_classical_6j),
            ("ising_braid", check_ising_braid), ("groups", check_groups), ("mednykh", check_mednykh)]


def _refusal_cases():
    def forged_central():
        verify_central_claim(ribbons()["fibonacci"], Fraction(6, 5))

    def wrong_square_d():
        fib = ribbons()["fibonacci"]
        central_charge_mod8(fib, fib.dims[1])

    def negative_d():
        rb = ribbons()["semion_q8"]
        K = rb.K
        central_charge_mod8(rb, k_neg(K, K.add(K.zeta(1), K.zeta(7))))

    def symmetric(exp):
        def run():
            cat, dims, _ = _guard(_fp.pointed_model, [2], [[exp]], 2)
            modular_defects(ribbon_of(cat, dims, "symmetric"))
        return run

    def ising_q8():
        _guard(_fp.ising_model, Cyc(8))

    def fib_q8():
        fibonacci_cat(Cyc(8))

    def su2_3_q8():
        SU2Level(3, Cyc(8))

    def forged_closure():
        K, gens, _ = ising_generators()
        el, w = closure(K, gens, 1000)
        verify_closure(K, gens, el[:-1], w[:-1])

    def low_bound():
        K, gens, _ = ising_generators()
        closure(K, gens, 100)

    def latin_loop():
        Group(LATIN5)

    def monoid():
        Group([[0, 1], [1, 1]])

    def constant():
        Group([[0, 0], [0, 0]])

    def wrong_degrees():
        verify_degrees(q8(), [1] * 8)

    def forged_count():
        verify_surface_claim(q8(), 2, 2177)

    def float_entry():
        Group([[0, 1], [1, 0.0]])

    def level_seven():
        SU2Level(7)

    def non_normal():
        s3 = sym(3)
        t = next(i for i in range(6) if s3.order(i) == 2)
        s3.quotient(s3.generated([t]))

    def non_subgroup():
        s3 = sym(3)
        ts = [i for i in range(6) if s3.order(i) == 2]
        s3.quotient([s3.e, ts[0], ts[1]])

    def non_real_sign():
        K = Cyc(8)
        real_sign(K, K.zeta(1))

    return [("refusal:forged_central_charge", forged_central), ("refusal:d_wrong_square", wrong_square_d),
            ("refusal:d_negative", negative_d), ("refusal:trivial_z2_braiding", symmetric(0)),
            ("refusal:svec_braiding", symmetric(1)), ("refusal:ising_in_q_zeta8", ising_q8),
            ("refusal:fibonacci_in_q_zeta8", fib_q8), ("refusal:su2_level3_in_q_zeta8", su2_3_q8),
            ("refusal:forged_closure", forged_closure), ("refusal:closure_bound", low_bound),
            ("refusal:latin_loop", latin_loop), ("refusal:monoid", monoid), ("refusal:constant_table", constant),
            ("refusal:wrong_degrees", wrong_degrees), ("refusal:forged_surface_count", forged_count),
            ("refusal:float_entry", float_entry), ("refusal:level_seven", level_seven),
            ("refusal:non_normal_quotient", non_normal), ("refusal:non_subgroup_quotient", non_subgroup),
            ("refusal:non_real_sign", non_real_sign)]


def run_cases(slow=False):
    out = []
    for name, fn in _valid_cases(slow):
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": str(detail)})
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
    ap.add_argument("--slow", action="store_true", help="also SU(2)_5 and SU(2)_6")
    args = ap.parse_args(argv)
    results = run_cases(args.slow)
    ok = all(r["ok"] for r in results)
    if args.json:
        print(json.dumps({"ok": ok, "results": results}, indent=2))
    else:
        for r in results:
            print(f"{'OK  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        print("ALL OK" if ok else "FAILURES")
    return 0 if ok else 1


if __name__ == "__main__":
    sys.exit(main())
