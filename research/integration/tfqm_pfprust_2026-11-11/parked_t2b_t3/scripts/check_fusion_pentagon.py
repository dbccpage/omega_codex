#!/usr/bin/env python3
"""Exact check of fusion-ring laws, Frobenius-Perron dimensions, pinned F- and R-data of
standard anyon models (pentagon and both hexagons over cyclotomic fields), the perturbation
defect census, a Verlinde negative control and the level-2 Turaev-Viro (Ising) pentagon.
Every figure is FINITE_COMPUTATION.

Sources (read-only references, statements reconstructed; no legacy data file is loaded):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_fusion_categories/src/fusion_ring.rs (ring laws and their first-defect
  order unit, commutativity, associativity, duality, reciprocity; the catalog rings;
  charge counts; characteristic polynomials; D^2 as the Perron eigenvalue of
  sum_a N_a N_{a*}), src/fusion_category.rs (F-symbol convention, pentagon scan, unit laws,
  gauge, dimension consistency), src/braided.rs (the two hexagon forms), src/catalog.rs
  (pinned Ising, Fibonacci, semion and pointed data), src/scalar.rs (sqrt 2 = zeta_8 +
  zeta_8^-1, phi = zeta_10 + zeta_10^-1), tests/core_fusion_categories/anyon_models.rs
  and ising.rs (the perturbed tuples), tests/core_majorana/majorana_parity_algebra.rs
  (Ising table mutants, sigma paths against Fock parity sectors) and
  code/rust/core_general_relativity/src/spin_foam.rs (`ising_f` from the q-Racah sum at
  q = exp(i pi/4), with the positive-root convention of core_number_theory quadratic.rs
  `sqrt_in`).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  dag/derivations/33_loop_quantum_gravity/tfq_2311_lqg_tv_level2_pentagon_target.md (the
  36 nonzero entries, orthogonality and the 3^9 pentagon claim, there on a transcribed
  table), code/python/src/fusion_categories/fusion_ring.py (a narrower twin with a
  hard-coded Ising match, not used) and code/python/src/majorana/majorana_mzm_ising.py
  (float dimensions with a 1e-12 tolerance, not used).

Carriers. Fusion tables are lists of Python ints (floats and bools refused). Q(zeta_n) is
the coefficient-vector carrier `Cyc` of scripts/check_odd_prime_mubs.py (vectors modulo
Phi_n), with an inverse added here by exact linear solving. Q(sqrt r) is a pair of
Fractions. Polynomials are lists of Fractions, low degree first.

Checks (valid controls):
- ring_laws: the catalog (Z_2, Z_3, Z_5, Z_2 x Z_3, Z_2 x Z_2 x Z_2, Ising, Fibonacci,
  semion, toric code, three-fermion, Rep(S3), SU(2)_k for k = 1..10) has no first defect;
  SU(2)_1 is the semion table and SU(2)_2 the Ising table; the Ising mutants of the source
  fail exactly at unit (label 1), commutativity (1, 2) and associativity at (1, 1, 2),
  outcome 0, counts 1 and 0; the doubled table 1 x 1 = 2 * 0 fails duality at label 1;
  reciprocity fails on the associativity mutant at (1, 1, 2) for the dual vector (0, 1, 2)
  and on Ising for the wrong dual vector (0, 2, 1).
- ising_paths: charge counts of sigma^(2L) are [2^(L-1), 0, 2^(L-1)] and of sigma^(2L-1)
  [0, 2^(L-1), 0] for L = 1..10, equal for n = 1..5 modes to the Fock parity sector sizes
  computed by enumerating the 2^n occupation strings; 400 sigmas give 2^199 exactly; the
  mixed words of the source have the stated path counts.
- fp_dimensions: characteristic polynomials of the fusion matrices (Faddeev-LeVerrier
  over Q, integrality checked): Fibonacci x^2 - x - 1, Ising x^3 - 2x. The largest real
  root is certified by a rational interval (lo, hi) found by Sturm bisection (the
  builder) and re-checked without the builder: the squarefree part has exactly one root in
  (lo, hi) and none above hi, and the claimed number's minimal polynomial divides the
  characteristic polynomial and has its root there. Certified: Ising d = (1, sqrt 2, 1),
  D^2 = 4; Fibonacci d_tau = (1 + sqrt 5)/2, D^2 = (5 + sqrt 5)/2; Rep(S3) d = (1, 1, 2),
  D^2 = 6; SU(2)_4 d = (1, sqrt 3, 2, sqrt 3, 1), D^2 = 12; toric code D^2 = 4; SU(2)_5
  d_1 = the root of x^3 - x^2 - 2x + 1 in (1.8019, 1.8020), not rational, so not a
  quadratic surd. The certified d are characters of the ring and sum_a d_a^2 = D^2.
- models: Ising over Q(zeta_16), Fibonacci over Q(zeta_10) in the algebraic gauge,
  semion over Q(i), toric code and three-fermion over Q, D(Z_3) and Z_3 (k = 1, 2) over
  Q(zeta_3), Z_5 (k = 1..4) over Q(zeta_5): unit laws, invertible F-blocks, the pentagon,
  both hexagons, and the dimension consistency d_a d_{a*} [F^{a a* a}_a]_00
  [F^{a* a a*}_{a*}]_00 = 1. Each empty defect list is recomputed by an independent
  brute-force scan over all label tuples (admissibility read from the table, every
  summation label tried, inverse blocks checked by F F^-1 = 1), not by the path scan, for
  the pentagon and for both hexagons on every model (D(Z_3) and Z_5 included).
- census: the perturbed data of the source, recomputed: Fibonacci F[1,1] -> +phi^-1 (4
  pentagon tuples), F[0,1] -> 2 (7 tuples, the first three as in the source, all seven
  pinned as literals), R^{tt}_t -> zeta^-3 (5 + 5 hexagon tuples), R^{tt}_1 -> zeta^4
  (5 direct, 5 mirror); Ising F[psi,psi] -> +1/sqrt 2 (12 tuples, the block singular),
  R^{ss}_psi -> zeta^-3 (8 + 8), R^{s psi}_s -> +i (direct empty, mirror 6); toric code
  R^{em}_eps = +1 (6 + 6), three-fermion with the same flip (6 + 6); semion R^{ss}_1 = +-1
  (the single tuple [1,1,1,1,0,0] in both forms). Every list is a literal, every tuple
  reads the perturbed entry, and each list is re-derived by the independent scan.
- verlinde: the toric-code S~ reproduces the ring; S~[1][2] = 1 does not.
- tv_level2: ising_f from the q-Racah sum over Q(sqrt 2): quantum dimensions (1, sqrt 2, 1)
  with d1^2 - d0 = d2 and d1 d2 - d1 = 0, 36 nonzero entries of 729, orthogonality on every
  admissible block, and the pentagon on all 3^9 = 19683 label assignments; values in
  {0, +-1, +-sqrt(2)/2} and every unit-leg entry 1. Compared with the catalog Ising F of
  ising_model (each Q(sqrt 2) value embedded in Q(zeta_16), sqrt 2 = zeta_8 + zeta_8^-1): six
  entries differ, and the unit-gauge invariant d_sigma [F^{sss}_s]_00 is -1 for ising_f and
  +1 for the catalog, so the q-Racah table is not the catalog Ising data in another
  unit-fixing gauge (both satisfy the pentagon).

Refusals: float and bool entries, wrong table shape, rank 0; a forged FP certificate (the
conjugate (5 - sqrt 5)/2 for Fibonacci D^2, d_sigma = 1 for Ising, an interval holding two
roots); a forged empty pentagon defect list and a forged list missing one tuple for
perturbed Fibonacci; a braided structure on the singular perturbed Ising block; Ising in
Q(zeta_8) (no zeta_16); the Galois-conjugate Fibonacci dimension 1 - phi (disagrees with
F); a wrong-shape Verlinde matrix; a label above 2 in ising_f; a mirror hexagon list
computed with R^{xy} in place of R^{yx} (the mirror-form tamper) for perturbed Ising.

Not checked: modular data, twists, central charges and Frobenius-Schur indicators (T28);
any classification of fusion categories; existence of F-data for rings without them;
anything beyond these finite exact data.

Usage: python3 scripts/check_fusion_pentagon.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control
is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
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


# Q(zeta_n) carrier shared with check_odd_prime_mubs.py.
_mubs = _load("odd_prime_mubs_for_fusion_pentagon", "scripts/check_odd_prime_mubs.py")
Cyc = _mubs.Cyc


class Refusal(Exception):
    """An input or a claim was rejected."""


class CheckFailure(Exception):
    """A valid control did not give its stated value."""


def expect(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def _nat(x):
    if type(x) is not int or x < 0:
        raise Refusal(f"multiplicity {x!r} is not a non-negative int")
    return x


def _exact(x):
    if type(x) is bool or not isinstance(x, (int, Fraction)):
        raise Refusal(f"entry {x!r} is not an exact int or Fraction")
    return Fraction(x)


# ================================================================ fusion rings
MAX_RANK = 32


class Table:
    """A declared fusion table: n[(a * rank + b) * rank + c] = N_ab^c."""

    def __init__(self, rank, n):
        if type(rank) is not int or not 1 <= rank <= MAX_RANK:
            raise Refusal(f"rank {rank!r} outside 1..{MAX_RANK}")
        n = list(n)
        if len(n) != rank ** 3:
            raise Refusal(f"table of rank {rank} needs {rank ** 3} entries, got {len(n)}")
        self.rank = rank
        self.n = [_nat(x) for x in n]

    @classmethod
    def from_nested(cls, nested):
        return cls(len(nested), [x for plane in nested for row in plane for x in row])

    def at(self, a, b, c):
        return self.n[(a * self.rank + b) * self.rank + c]

    def fuse(self, a, b):
        return [c for c in range(self.rank) if self.at(a, b, c)]


def dual_labels(T):
    """The dual of each label, or ("duality", a) for the first label without one."""
    dual = []
    for a in range(T.rank):
        found = [b for b in range(T.rank) if T.at(a, b, 0)]
        if len(found) != 1 or T.at(a, found[0], 0) != 1:
            return ("duality", a)
        dual.append(found[0])
    for a in range(T.rank):
        if dual[dual[a]] != a:
            return ("duality", a)
    return dual


def reciprocity_defect(T, dual):
    r = T.rank
    for a in range(r):
        for b in range(r):
            for c in range(r):
                here = T.at(a, b, c)
                if here != T.at(dual[a], c, b) or here != T.at(c, dual[b], a):
                    return ("reciprocity", (a, b, c))
    return None


def first_defect(T):
    """First failing law in the source order: unit, commutativity, associativity, duality,
    reciprocity. None when the table is a commutative fusion ring."""
    r = T.rank
    for a in range(r):
        for c in range(r):
            e = 1 if c == a else 0
            if T.at(0, a, c) != e or T.at(a, 0, c) != e:
                return ("unit", a)
    for x in range(r):
        for y in range(x + 1, r):
            if any(T.at(x, y, c) != T.at(y, x, c) for c in range(r)):
                return ("commutativity", x, y)
    for a in range(r):
        for b in range(r):
            for c in range(r):
                for d in range(r):
                    left = sum(T.at(a, b, e) * T.at(e, c, d) for e in range(r))
                    right = sum(T.at(b, c, f) * T.at(a, f, d) for f in range(r))
                    if left != right:
                        return ("associativity", (a, b, c), d, left, right)
    dual = dual_labels(T)
    if isinstance(dual, tuple):
        return dual
    return reciprocity_defect(T, dual)


def pointed_table(moduli):
    order = 1
    for m in moduli:
        if type(m) is not int or m < 2:
            raise Refusal(f"cyclic factor {m!r} is not an int >= 2")
        order *= m
    if order > MAX_RANK:
        raise Refusal(f"group order {order} exceeds {MAX_RANK}")

    def digits(x):
        out = []
        for m in moduli:
            out.append(x % m)
            x //= m
        return out

    def label(ds):
        x, stride = 0, 1
        for d, m in zip(ds, moduli):
            x += d * stride
            stride *= m
        return x

    n = [0] * order ** 3
    for a in range(order):
        for b in range(order):
            c = label([(x + y) % m for x, y, m in zip(digits(a), digits(b), moduli)])
            n[(a * order + b) * order + c] = 1
    return Table(order, n), digits


ISING_NESTED = [[[1, 0, 0], [0, 1, 0], [0, 0, 1]],
                [[0, 1, 0], [1, 0, 1], [0, 1, 0]],
                [[0, 0, 1], [0, 1, 0], [1, 0, 0]]]


def ising_table():
    return Table.from_nested(ISING_NESTED)


def fibonacci_table():
    return Table.from_nested([[[1, 0], [0, 1]], [[0, 1], [1, 1]]])


def rep_s3_table():
    return Table.from_nested([[[1, 0, 0], [0, 1, 0], [0, 0, 1]],
                              [[0, 1, 0], [1, 0, 0], [0, 0, 1]],
                              [[0, 0, 1], [0, 0, 1], [1, 1, 1]]])


def su2_table(k):
    if type(k) is not int or k < 1 or k + 1 > MAX_RANK:
        raise Refusal(f"level {k!r} outside 1..{MAX_RANK - 1}")
    r = k + 1
    n = [0] * r ** 3
    for i in range(r):
        for j in range(r):
            for l in range(abs(i - j), min(i + j, 2 * k - i - j) + 1):
                if (i + j + l) % 2 == 0:
                    n[(i * r + j) * r + l] = 1
    return Table(r, n)


def catalog_tables():
    return {
        "Z2": pointed_table([2])[0], "Z3": pointed_table([3])[0], "Z5": pointed_table([5])[0],
        "Z2xZ3": pointed_table([2, 3])[0], "Z2^3": pointed_table([2, 2, 2])[0],
        "ising": ising_table(), "fibonacci": fibonacci_table(),
        "semion": pointed_table([2])[0], "toric_code": pointed_table([2, 2])[0],
        "three_fermion": pointed_table([2, 2])[0], "rep_s3": rep_s3_table(),
        **{f"su2_{k}": su2_table(k) for k in range(1, 11)},
    }


def ising_mutants():
    def copy():
        return [[list(row) for row in plane] for plane in ISING_NESTED]
    unit = copy()
    unit[0][1] = [0, 0, 1]
    lopsided = copy()
    lopsided[2][1] = [1, 0, 0]
    absorbs = copy()
    absorbs[1][2] = [0, 0, 1]
    absorbs[2][1] = [0, 0, 1]
    return {"unit": Table.from_nested(unit), "lopsided": Table.from_nested(lopsided),
            "psi_absorbs": Table.from_nested(absorbs)}


def check_ring_laws():
    tables = catalog_tables()
    for name, T in tables.items():
        d = first_defect(T)
        expect(d is None, f"{name}: unexpected defect {d}")
    expect(tables["su2_1"].n == tables["semion"].n, "SU(2)_1 is not the semion table")
    expect(tables["su2_2"].n == tables["ising"].n, "SU(2)_2 is not the Ising table")
    expect(tables["su2_3"].fuse(2, 2) == [0, 2], "SU(2)_3 truncation")
    m = ising_mutants()
    expect(first_defect(m["unit"]) == ("unit", 1), "unit mutant")
    expect(first_defect(m["lopsided"]) == ("commutativity", 1, 2), "commutativity mutant")
    expect(first_defect(m["psi_absorbs"]) == ("associativity", (1, 1, 2), 0, 1, 0),
           f"associativity mutant: {first_defect(m['psi_absorbs'])}")
    doubled = Table.from_nested([[[1, 0], [0, 1]], [[0, 1], [2, 0]]])
    expect(first_defect(doubled) == ("duality", 1), "doubled table")
    expect(reciprocity_defect(m["psi_absorbs"], [0, 1, 2]) == ("reciprocity", (1, 1, 2)),
           "reciprocity on the associativity mutant")
    expect(reciprocity_defect(ising_table(), [0, 1, 2]) is None, "Ising reciprocity")
    expect(reciprocity_defect(ising_table(), [0, 2, 1]) is not None, "wrong dual vector")
    return f"{len(tables)} tables lawful; 3 Ising mutants, doubled table and 2 reciprocity cases refused by the named law"


def path_counts(T, word):
    counts = [1] + [0] * (T.rank - 1)
    for w in word:
        if type(w) is not int or not 0 <= w < T.rank:
            raise Refusal(f"label {w!r} outside the table")
        counts = [sum(counts[a] * T.at(a, w, c) for a in range(T.rank)) for c in range(T.rank)]
    return counts


def fock_parity_sizes(modes):
    even = sum(1 for s in range(2 ** modes) if bin(s).count("1") % 2 == 0)
    return even, 2 ** modes - even


def check_ising_paths():
    T = ising_table()
    for L in range(1, 11):
        half = 2 ** (L - 1)
        expect(path_counts(T, [1] * (2 * L)) == [half, 0, half], f"sigma^{2 * L}")
        expect(path_counts(T, [1] * (2 * L - 1)) == [0, half, 0], f"sigma^{2 * L - 1}")
    for n in range(1, 6):
        even, odd = fock_parity_sizes(n)
        expect(path_counts(T, [1] * (2 * n)) == [even, 0, odd], f"Fock n = {n}")
        expect(path_counts(T, [1] * (2 * n - 1)) == [0, even, 0], f"Fock odd n = {n}")
    expect(path_counts(T, []) == [1, 0, 0], "empty word")
    expect(path_counts(T, [2, 2, 2]) == [0, 0, 1], "psi^3")
    expect(path_counts(T, [1] * 400)[0] == 2 ** 199, "400 sigmas")
    expect(path_counts(T, [1, 1, 1, 1])[0] == 2, "sigma^4 -> 1")
    expect(path_counts(T, [1, 2, 1])[2] == 1 and path_counts(T, [1, 2, 1])[0] == 1, "sigma psi sigma")
    expect(path_counts(T, [1])[0] == 0, "sigma -> 1")
    return "sigma paths for L = 1..10, Fock parity sectors n = 1..5, 2^199 at 400 copies"


# ================================================================ polynomials over Q
def ptrim(p):
    p = [Fraction(x) for x in p]
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p


def peval(p, x):
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pderiv(p):
    return ptrim([i * p[i] for i in range(1, len(p))] or [0])


def pdivmod(a, b):
    a, b = ptrim(a), ptrim(b)
    if b == [0]:
        raise Refusal("division by the zero polynomial")
    q = [Fraction(0)] * max(1, len(a) - len(b) + 1)
    a = list(a)
    while len(a) >= len(b) and a != [0]:
        c = a[-1] / b[-1]
        s = len(a) - len(b)
        q[s] = c
        for i, bi in enumerate(b):
            a[s + i] -= c * bi
        a = ptrim(a[:-1] if len(a) > 1 and a[-1] == 0 else a)
    return ptrim(q), ptrim(a)


def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while b != [0]:
        a, b = b, pdivmod(a, b)[1]
    return [x / a[-1] for x in a]


def squarefree(p):
    g = pgcd(p, pderiv(p))
    return pdivmod(p, g)[0]


def sturm(p):
    seq = [ptrim(p), pderiv(p)]
    while seq[-1] != [0]:
        r = pdivmod(seq[-2], seq[-1])[1]
        if r == [0]:
            break
        seq.append([-x for x in r])
    return seq


def sign_changes(seq, x):
    signs = [s for s in ((peval(q, x) > 0) - (peval(q, x) < 0) for q in seq) if s]
    return sum(1 for u, v in zip(signs, signs[1:]) if u != v)


def count_roots(p, lo, hi):
    """Distinct real roots of p in (lo, hi); p must not vanish at lo or hi."""
    if peval(p, lo) == 0 or peval(p, hi) == 0:
        raise Refusal("an interval endpoint is a root")
    seq = sturm(p)
    return sign_changes(seq, lo) - sign_changes(seq, hi)


def cauchy_bound(p):
    p = ptrim(p)
    return 1 + max(abs(c / p[-1]) for c in p[:-1]) if len(p) > 1 else Fraction(1)


def charpoly(M):
    """det(x I - M) by Faddeev-LeVerrier over Q; integer coefficients are checked."""
    n = len(M)
    M = [[_exact(x) for x in row] for row in M]
    coeffs = [Fraction(0)] * (n + 1)
    coeffs[n] = Fraction(1)
    Mk = [[Fraction(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        # Mk = M (M_{k-1} + c_{n-k+1} I)
        prev = [[Mk[i][j] + (coeffs[n - k + 1] if i == j else 0) for j in range(n)] for i in range(n)]
        Mk = [[sum(M[i][t] * prev[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        coeffs[n - k] = -sum(Mk[i][i] for i in range(n)) / k
    if any(c.denominator != 1 for c in coeffs):
        raise CheckFailure("characteristic polynomial is not integral")
    return [int(c) for c in coeffs]


def fusion_matrix(T, a):
    return [[T.at(a, b, c) for c in range(T.rank)] for b in range(T.rank)]


def global_matrix(T):
    dual = dual_labels(T)
    if isinstance(dual, tuple):
        raise Refusal(f"no dual: {dual}")
    r = T.rank
    tot = [[0] * r for _ in range(r)]
    for a in range(r):
        A, B = fusion_matrix(T, a), fusion_matrix(T, dual[a])
        for i in range(r):
            for j in range(r):
                tot[i][j] += sum(A[i][t] * B[t][j] for t in range(r))
    return tot


def largest_root_interval(p, width=Fraction(1, 10 ** 6)):
    """Builder: a rational interval (lo, hi) holding the largest real root of p alone."""
    s = squarefree(p)
    hi = cauchy_bound(s) + 1
    lo = -hi
    while peval(s, lo) == 0:
        lo -= 1
    if count_roots(s, lo, hi) == 0:
        raise Refusal("no real root")
    while hi - lo > width or count_roots(s, lo, hi) != 1:
        mid = (lo + hi) / 2
        bump = (hi - lo) / 7
        while peval(s, mid) == 0:
            mid += bump
            bump /= 3
        if count_roots(s, mid, hi) >= 1:
            lo = mid
        else:
            hi = mid
    return lo, hi


def qsqrt_sign(x, y, r):
    """Sign of x + y sqrt(r), r > 0 not a square, exactly."""
    if y == 0:
        return (x > 0) - (x < 0)
    if x == 0 or (x > 0) == (y > 0):
        return 1 if (x > 0 or (x == 0 and y > 0)) else -1
    # opposite signs: compare x^2 with y^2 r
    big = x * x - y * y * r
    return ((x > 0) - (x < 0)) if big > 0 else ((y > 0) - (y < 0))


def minpoly(claim):
    kind = claim["kind"]
    if kind == "rational":
        return [-_exact(claim["value"]), Fraction(1)]
    if kind == "quadratic":
        a, b, r = _exact(claim["a"]), _exact(claim["b"]), claim["r"]
        if type(r) is not int or r < 2 or any(r % (q * q) == 0 for q in range(2, r)):
            raise Refusal(f"radicand {r!r} is not a squarefree int >= 2")
        if b == 0:
            raise Refusal("a quadratic claim needs b != 0")
        return [a * a - b * b * r, -2 * a, Fraction(1)]
    if kind == "cubic":
        m = ptrim([_exact(x) for x in claim["minpoly"]])
        if len(m) != 4 or m[-1] != 1:
            raise Refusal("a cubic claim needs a monic cubic")
        for root in _rational_root_candidates(m):
            if peval(m, root) == 0:
                raise Refusal("the claimed cubic has a rational root (reducible)")
        return m
    raise Refusal(f"unknown claim kind {kind!r}")


def _rational_root_candidates(m):
    den = 1
    for c in m:
        den = den * c.denominator // _gcd(den, c.denominator)
    ints = [int(c * den) for c in m]
    a0, an = abs(ints[0]), abs(ints[-1])
    if a0 == 0:
        return [Fraction(0)]
    ps = [d for d in range(1, a0 + 1) if a0 % d == 0]
    qs = [d for d in range(1, an + 1) if an % d == 0]
    return [Fraction(s * x, y) for x in ps for y in qs for s in (1, -1)]


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def verify_largest_root(p, claim, interval):
    """Checker (does not call the builder): the claimed number is the largest real root."""
    lo, hi = (_exact(x) for x in interval)
    if not lo < hi:
        raise Refusal("empty interval")
    s = squarefree(p)
    top = cauchy_bound(s) + 1
    if hi < top and count_roots(s, hi, top) != 0:
        raise Refusal("a root of the polynomial lies above the interval")
    if count_roots(s, lo, hi) != 1:
        raise Refusal("the interval does not isolate one root")
    m = minpoly(claim)
    if pdivmod(p, m)[1] != [0]:
        raise Refusal("the claimed minimal polynomial does not divide the polynomial")
    if count_roots(squarefree(m), lo, hi) < 1:
        raise Refusal("the claimed number is not in the interval")
    if claim["kind"] == "rational":
        v = _exact(claim["value"])
        if not lo < v < hi:
            raise Refusal("the rational claim is outside the interval")
    if claim["kind"] == "quadratic":
        a, b, r = _exact(claim["a"]), _exact(claim["b"]), claim["r"]
        if qsqrt_sign(a - lo, b, r) <= 0 or qsqrt_sign(hi - a, -b, r) <= 0:
            raise Refusal("the claimed surd is the other root of its minimal polynomial")
    return True


def _q(a, b=0, r=None):
    return {"kind": "quadratic", "a": Fraction(a), "b": Fraction(b), "r": r} if b else \
        {"kind": "rational", "value": Fraction(a)}


FP_CLAIMS = {
    # ring: (dimensions, D^2)
    "ising": ([_q(1), _q(0, 1, 2), _q(1)], _q(4)),
    "fibonacci": ([_q(1), _q(Fraction(1, 2), Fraction(1, 2), 5)],
                  _q(Fraction(5, 2), Fraction(1, 2), 5)),
    "rep_s3": ([_q(1), _q(1), _q(2)], _q(6)),
    "su2_4": ([_q(1), _q(0, 1, 3), _q(2), _q(0, 1, 3), _q(1)], _q(12)),
    "toric_code": ([_q(1)] * 4, _q(4)),
}


def _claim_value(claim):
    """(x, y, r) with value x + y sqrt r (r = 1 for rationals)."""
    if claim["kind"] == "rational":
        return claim["value"], Fraction(0), 1
    return claim["a"], claim["b"], claim["r"]


def check_character(T, dims):
    """d_a d_b = sum_c N_ab^c d_c exactly; all d in one Q(sqrt r)."""
    vals = [_claim_value(c) for c in dims]
    rs = {r for _, y, r in vals if y}
    if len(rs) > 1:
        raise Refusal("dimensions in different quadratic fields")
    r = rs.pop() if rs else 1
    for a in range(T.rank):
        for b in range(T.rank):
            xa, ya, _ = vals[a]
            xb, yb, _ = vals[b]
            px, py = xa * xb + ya * yb * r, xa * yb + ya * xb
            sx = sum(T.at(a, b, c) * vals[c][0] for c in range(T.rank))
            sy = sum(T.at(a, b, c) * vals[c][1] for c in range(T.rank))
            if (px, py) != (sx, sy):
                raise Refusal(f"not a character at ({a}, {b})")
    return r, vals


def check_fp_dimensions():
    tables = catalog_tables()
    expect(charpoly(fusion_matrix(tables["fibonacci"], 1)) == [-1, -1, 1], "Fibonacci charpoly")
    expect(charpoly(fusion_matrix(tables["ising"], 1)) == [0, -2, 0, 1], "Ising charpoly")
    done = []
    for name, (dims, d2) in FP_CLAIMS.items():
        T = tables[name]
        for a, claim in enumerate(dims):
            p = charpoly(fusion_matrix(T, a))
            verify_largest_root(p, claim, largest_root_interval(p))
        p = charpoly(global_matrix(T))
        verify_largest_root(p, d2, largest_root_interval(p))
        r, vals = check_character(T, dims)
        sx = sum(x * x + y * y * r for x, y, _ in vals)
        sy = sum(2 * x * y for x, y, _ in vals)
        dx, dy, _ = _claim_value(d2)
        expect((sx, sy) == (dx, dy), f"{name}: sum d^2 != D^2")
        done.append(name)
    # SU(2)_5: d_1 = 2 cos(pi/7), a cubic irrational.
    p = charpoly(fusion_matrix(su2_table(5), 1))
    lo, hi = largest_root_interval(p)
    cubic = {"kind": "cubic", "minpoly": [1, -2, -1, 1]}
    verify_largest_root(p, cubic, (lo, hi))
    expect(Fraction(18019, 10000) < lo and hi < Fraction(18020, 10000), "2cos(pi/7) enclosure")
    return f"certified d and D^2 for {', '.join(done)}; SU(2)_5 d_1 the root of x^3 - x^2 - 2x + 1 in ({lo}, {hi})"


# ================================================================ Q(zeta_n) helpers
def k_one(K):
    return K.of(1)


def k_neg(K, a):
    return K.scale(-1, a)


def k_is_zero(a):
    return all(x == 0 for x in a)


def k_inv(K, a):
    """Inverse in Q(zeta_n) by solving (multiplication by a) x = 1."""
    n = K.deg
    cols = [K.mul(a, K.reduce([0] * j + [1])) for j in range(n)]
    M = [[Fraction(cols[j][i]) for j in range(n)] + [Fraction(1 if i == 0 else 0)] for i in range(n)]
    for c in range(n):
        piv = next((i for i in range(c, n) if M[i][c] != 0), None)
        if piv is None:
            raise Refusal("zero divisor: no inverse")
        M[c], M[piv] = M[piv], M[c]
        pv = M[c][c]
        M[c] = [x / pv for x in M[c]]
        for i in range(n):
            if i != c and M[i][c] != 0:
                f = M[i][c]
                M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return tuple(M[i][n] for i in range(n))


def require_root(K, order):
    if K.n % order != 0:
        raise Refusal(f"Q(zeta_{K.n}) has no primitive {order}-th root of unity")


def zeta(K, order, k):
    require_root(K, order)
    return K.zeta((K.n // order) * k)


def mat_inv(K, A):
    """Inverse of a square matrix over K, or None when singular."""
    n = len(A)
    one, zero = k_one(K), K.zero()
    M = [list(row) + [one if i == j else zero for j in range(n)] for i, row in enumerate(A)]
    for c in range(n):
        piv = next((i for i in range(c, n) if not k_is_zero(M[i][c])), None)
        if piv is None:
            return None
        M[c], M[piv] = M[piv], M[c]
        inv = k_inv(K, M[c][c])
        M[c] = [K.mul(inv, x) for x in M[c]]
        for i in range(n):
            if i != c and not k_is_zero(M[i][c]):
                f = M[i][c]
                M[i] = [K.sub(x, K.mul(f, y)) for x, y in zip(M[i], M[c])]
    return [row[n:] for row in M]


# ================================================================ categories
class Category:
    """A multiplicity-free fusion category with F (and optionally R) over K."""

    def __init__(self, K, T, f_entry, r_entry=None):
        self.K, self.T, self.r = K, T, T.rank
        if any(x > 1 for x in T.n):
            raise Refusal("multiplicity above 1: scalar F-symbols need a multiplicity-free ring")
        self.blocks = {}
        for a in range(self.r):
            for b in range(self.r):
                for c in range(self.r):
                    for d in range(self.r):
                        rows = [e for e in range(self.r) if T.at(a, b, e) and T.at(e, c, d)]
                        cols = [f for f in range(self.r) if T.at(b, c, f) and T.at(a, f, d)]
                        if not rows and not cols:
                            continue
                        if len(rows) != len(cols):
                            raise Refusal(f"block {(a, b, c, d)} is not square")
                        m = [[f_entry((a, b, c, d), e, f) for f in cols] for e in rows]
                        self.blocks[(a, b, c, d)] = (rows, cols, m)
        self.inverse = {}
        self.singular = []
        for labels, (rows, cols, m) in self.blocks.items():
            inv = mat_inv(K, m)
            if inv is None:
                self.singular.append(labels)
            else:
                self.inverse[labels] = (cols, rows, inv)
        self.R = None
        if r_entry is not None:
            if self.singular:
                raise Refusal(f"singular F-block {self.singular[0]}: no braided structure")
            self.R = {}
            for a in range(self.r):
                for b in range(self.r):
                    for c in T.fuse(a, b):
                        v = r_entry((a, b, c))
                        if k_is_zero(v):
                            raise Refusal(f"R-symbol at {(a, b, c)} is zero")
                        self.R[(a, b, c)] = v

    def f(self, labels, e, f):
        blk = self.blocks.get(labels)
        if blk is None or e not in blk[0] or f not in blk[1]:
            return None
        return blk[2][blk[0].index(e)][blk[1].index(f)]

    def finv(self, labels, f, e):
        blk = self.inverse.get(labels)
        if blk is None or f not in blk[0] or e not in blk[1]:
            return None
        return blk[2][blk[0].index(f)][blk[1].index(e)]


def with_f(cat, labels, e, f, value, r_entry=None):
    def entry(lab, x, y):
        return value if (lab, x, y) == (labels, e, f) else cat.f(lab, x, y)
    return Category(cat.K, cat.T, entry, r_entry)


def unit_defects(cat):
    one = k_one(cat.K)
    return [lab for lab, (rows, cols, m) in cat.blocks.items()
            if 0 in lab[:3] and not (len(rows) == 1 and m[0][0] == one)]


def pentagon_defects(cat):
    """Builder: the path scan of the source, every violated tuple in lexicographic order."""
    K, T, r = cat.K, cat.T, cat.r
    fuse = [[T.fuse(a, b) for b in range(r)] for a in range(r)]
    out = []
    for a in range(r):
        for b in range(r):
            for c in range(r):
                for d in range(r):
                    left = sorted((e, f, g) for f in fuse[a][b] for g in fuse[f][c] for e in fuse[g][d])
                    right = {}
                    for l in fuse[c][d]:
                        for k in fuse[b][l]:
                            for e in fuse[a][k]:
                                right.setdefault(e, []).append((k, l))
                    for e, f, g in left:
                        for k, l in sorted(right.get(e, [])):
                            x, y = cat.f((f, c, d, e), g, l), cat.f((a, b, l, e), f, k)
                            lhs = K.mul(x, y) if x is not None and y is not None else K.zero()
                            rhs = K.zero()
                            for h in fuse[b][c]:
                                p, q, s = cat.f((a, b, c, g), f, h), cat.f((a, h, d, e), g, k), cat.f((b, c, d, k), h, l)
                                if p is not None and q is not None and s is not None:
                                    rhs = K.add(rhs, K.mul(K.mul(p, q), s))
                            if lhs != rhs:
                                out.append((a, b, c, d, e, f, g, k, l))
    return out


def _entry0(cat, labels, e, f):
    v = cat.f(labels, e, f)
    return cat.K.zero() if v is None else v


def pentagon_defects_independent(cat):
    """Checker: every 9-tuple whose six boundary vertices are admissible (both sides vanish
    otherwise), every summation label h tried, entries read as zero off the blocks."""
    K, T, r = cat.K, cat.T, cat.r
    out = []
    rng = range(r)
    for a in rng:
        for b in rng:
            for f in rng:
                if not T.at(a, b, f):
                    continue
                for c in rng:
                    for g in rng:
                        if not T.at(f, c, g):
                            continue
                        for d in rng:
                            for e in rng:
                                if not T.at(g, d, e):
                                    continue
                                for l in rng:
                                    if not T.at(c, d, l):
                                        continue
                                    for k in rng:
                                        if not (T.at(b, l, k) and T.at(a, k, e)):
                                            continue
                                        lhs = K.mul(_entry0(cat, (f, c, d, e), g, l), _entry0(cat, (a, b, l, e), f, k))
                                        rhs = K.zero()
                                        for h in rng:
                                            rhs = K.add(rhs, K.mul(K.mul(_entry0(cat, (a, b, c, g), f, h),
                                                                         _entry0(cat, (a, h, d, e), g, k)),
                                                                   _entry0(cat, (b, c, d, k), h, l)))
                                        if lhs != rhs:
                                            out.append((a, b, c, d, e, f, g, k, l))
    return sorted(out)


def verify_pentagon_claim(cat, claimed):
    """Refuse a claimed defect list that the independent scan does not reproduce."""
    actual = pentagon_defects_independent(cat)
    if sorted(tuple(t) for t in claimed) != actual:
        raise Refusal(f"claimed pentagon defects {len(claimed)} differ from the recomputed {len(actual)}")
    return actual


def _r_form(cat, form, x, y, z):
    if form == "direct":
        return cat.R.get((x, y, z))
    v = cat.R.get((y, x, z))
    return None if v is None else k_inv(cat.K, v)


def hexagon_defects(cat, form):
    """Builder: the scan of braided.rs for one form, tuples (a, b, c, d, e, g)."""
    K, T, r = cat.K, cat.T, cat.r
    out = []
    for a in range(r):
        for b in range(r):
            for c in range(r):
                for d in range(r):
                    blk = cat.blocks.get((a, b, c, d))
                    if blk is None:
                        continue
                    rows, cols, _ = blk
                    targets = [g for g in range(r) if T.at(a, c, g) and T.at(g, b, d)]
                    for e in rows:
                        for g in targets:
                            x = _r_form(cat, form, e, c, d)
                            fi = cat.finv((c, a, b, d), e, g)
                            lhs = K.mul(x, fi) if x is not None and fi is not None else K.zero()
                            rhs = K.zero()
                            rac = _r_form(cat, form, a, c, g)
                            if rac is not None:
                                for f in cols:
                                    rbc = _r_form(cat, form, b, c, f)
                                    fv, fi2 = cat.f((a, b, c, d), e, f), cat.finv((a, c, b, d), f, g)
                                    if rbc is None or fv is None or fi2 is None:
                                        continue
                                    rhs = K.add(rhs, K.mul(K.mul(K.mul(fv, rbc), fi2), rac))
                            if lhs != rhs:
                                out.append((a, b, c, d, e, g))
    return out


def verify_hexagon_claim(cat, form, claimed):
    """Refuse a claimed hexagon defect list unless the independent scan reproduces it."""
    actual = hexagon_defects_independent(cat, form)
    if sorted(claimed) != actual:
        raise Refusal(f"claimed {form} hexagon defects {len(claimed)} differ from the recomputed {len(actual)}")
    return actual


def hexagon_defects_independent(cat, form):
    """Checker: all rank^6 tuples, every f tried; inverse blocks checked by F F^-1 = 1."""
    K, r = cat.K, cat.r
    one, zero = k_one(K), K.zero()
    for labels, (rows, cols, m) in cat.blocks.items():
        _, _, inv = cat.inverse[labels]
        for i in range(len(rows)):
            for j in range(len(rows)):
                s = zero
                for t in range(len(cols)):
                    s = K.add(s, K.mul(m[i][t], inv[t][j]))
                if s != (one if i == j else zero):
                    raise CheckFailure(f"inverse block {labels} is wrong")

    # Every entry over the full label cube, zeros stored as None; no admissibility filter.
    rng = range(r)
    RR = {}
    for x in rng:
        for y in rng:
            for z in rng:
                v = _r_form(cat, form, x, y, z)
                RR[(x, y, z)] = None if v is None or k_is_zero(v) else v
    F0, FI = {}, {}
    for a in rng:
        for b in rng:
            for c in rng:
                for d in rng:
                    for e in rng:
                        for f in rng:
                            v = _entry0(cat, (a, b, c, d), e, f)
                            F0[(a, b, c, d, e, f)] = None if k_is_zero(v) else v
                            w = cat.finv((a, b, c, d), e, f)
                            FI[(a, b, c, d, e, f)] = None if w is None or k_is_zero(w) else w

    out = []
    for a in rng:
        for b in rng:
            for c in rng:
                for d in rng:
                    for e in rng:
                        for g in rng:
                            x, y = RR[(e, c, d)], FI[(c, a, b, d, e, g)]
                            lhs = zero if x is None or y is None else K.mul(x, y)
                            rhs = zero
                            rac = RR[(a, c, g)]
                            if rac is not None:
                                for f in rng:
                                    p1, p2, p3 = F0[(a, b, c, d, e, f)], RR[(b, c, f)], FI[(a, c, b, d, f, g)]
                                    if p1 is None or p2 is None or p3 is None:
                                        continue
                                    rhs = K.add(rhs, K.mul(K.mul(K.mul(p1, p2), p3), rac))
                            if lhs != rhs:
                                out.append((a, b, c, d, e, g))
    return out


def involves(t, labels, e2, f2):
    a, b, c, d, e, f, g, k, l = t
    a2, b2, c2, d2 = labels
    left = ((a2, b2, c2, d2) == (f, c, d, e) and (e2, f2) == (g, l)) or \
        ((a2, b2, c2, d2) == (a, b, l, e) and (e2, f2) == (f, k))
    right = ((a2, b2, c2, d2) == (a, b, c, g) and e2 == f) or \
        ((a2, c2, d2) == (a, d, e) and (e2, f2) == (g, k)) or \
        ((a2, b2, c2, d2) == (b, c, d, k) and f2 == l)
    return left or right


def reads_r(t, form, xyz):
    a, b, c, d, e, g = t
    x, y, z = xyz
    if form == "direct":
        return (x, y, z) == (e, c, d) or (x, y) == (b, c) or (x, y, z) == (a, c, g)
    return (x, y, z) == (c, e, d) or (x, y) == (c, b) or (x, y, z) == (c, a, g)


def verify_dimensions(cat, dims):
    """d_0 = 1, d_a != 0, d_a* = d_a, character, and the F-invariant (unit-normalised gauge)."""
    K, T = cat.K, cat.T
    one = k_one(K)
    dual = dual_labels(T)
    if dims[0] != one:
        raise Refusal("the unit has dimension other than 1")
    for a in range(T.rank):
        if k_is_zero(dims[a]) or dims[a] != dims[dual[a]]:
            raise Refusal(f"dimension of {a} is zero or not spherical")
        for b in range(T.rank):
            s = K.zero()
            for c in T.fuse(a, b):
                s = K.add(s, K.scale(T.at(a, b, c), dims[c]))
            if K.mul(dims[a], dims[b]) != s:
                raise Refusal(f"not a character at ({a}, {b})")
    for a in range(T.rank):
        x = cat.f((a, dual[a], a, a), 0, 0)
        y = cat.f((dual[a], a, dual[a], dual[a]), 0, 0)
        if K.mul(K.mul(dims[a], dims[dual[a]]), K.mul(x, y)) != one:
            raise Refusal(f"dimension of label {a} disagrees with the F-symbols")
    return True


# ---------------------------------------------------------------- pinned models
def ising_model(K=None, r=True):
    K = K or Cyc(16)
    z = lambda k: zeta(K, 16, k)
    sqrt2 = K.add(zeta(K, 8, 1), zeta(K, 8, -1))
    inv = k_inv(K, sqrt2)
    neg_inv, m1 = k_neg(K, inv), K.of(-1)

    def F(labels, e, f):
        if labels == (1, 1, 1, 1):
            return neg_inv if (e, f) == (2, 2) else inv
        if labels in ((1, 2, 1, 2), (2, 1, 2, 1)):
            return m1
        return k_one(K)

    def R(v):
        return {(1, 1, 0): z(-1), (1, 1, 2): z(3), (1, 2, 1): k_neg(K, z(4)),
                (2, 1, 1): k_neg(K, z(4)), (2, 2, 0): m1}.get(v, k_one(K))
    cat = Category(K, ising_table(), F, R if r else None)
    return cat, [k_one(K), sqrt2, k_one(K)], {"sqrt2": sqrt2, "inv": inv, "z": z}


def fibonacci_model():
    K = Cyc(10)
    z = lambda k: zeta(K, 10, k)
    phi = K.add(z(1), z(-1))
    inv = K.sub(phi, k_one(K))

    def F(labels, e, f):
        if labels == (1, 1, 1, 1):
            return {(0, 0): inv, (1, 0): inv, (1, 1): k_neg(K, inv)}.get((e, f), k_one(K))
        return k_one(K)

    def R(v):
        return {(1, 1, 0): z(-4), (1, 1, 1): z(3)}.get(v, k_one(K))
    cat = Category(K, fibonacci_table(), F, R)
    return cat, [k_one(K), phi], {"phi": phi, "inv": inv, "z": z}


def semion_model():
    K = Cyc(4)
    cat = Category(K, pointed_table([2])[0],
                   lambda lab, e, f: K.of(-1) if lab == (1, 1, 1, 1) else k_one(K),
                   lambda v: zeta(K, 4, 1) if v == (1, 1, 0) else k_one(K))
    return cat, [k_one(K)] * 2, {}


def pointed_model(moduli, exponents, order):
    """Trivial associator, R^{xy}_{x+y} = zeta_order^(sum B_ij x_i y_j order / gcd(m_i, m_j))."""
    K = Cyc(order)
    T, digits = pointed_table(moduli)

    def R(v):
        x, y, _ = v
        dx, dy = digits(x), digits(y)
        ex = 0
        for i, row in enumerate(exponents):
            for j, bij in enumerate(row):
                g = _gcd(moduli[i], moduli[j])
                if (bij * order) % g:
                    raise Refusal("the field lacks the needed root of unity")
                ex += bij * dx[i] * dy[j] * order // g
        return K.zeta(ex % order)
    cat = Category(K, T, lambda lab, e, f: k_one(K), R)
    return cat, [k_one(K)] * T.rank, {}


def models():
    return {
        "ising": ising_model(),
        "fibonacci": fibonacci_model(),
        "semion": semion_model(),
        "toric_code": pointed_model([2, 2], [[0, 1], [0, 0]], 2),
        "three_fermion": pointed_model([2, 2], [[1, 1], [0, 1]], 2),
        "double_z3": pointed_model([3, 3], [[0, 1], [0, 0]], 3),
        **{f"z3_k{k}": pointed_model([3], [[k]], 3) for k in (1, 2)},
        **{f"z5_k{k}": pointed_model([5], [[k]], 5) for k in (1, 2, 3, 4)},
    }


def check_model(name, entry):
    cat, dims, _ = entry
    expect(not cat.singular, f"{name}: singular blocks {cat.singular}")
    expect(unit_defects(cat) == [], f"{name}: unit defects")
    expect(pentagon_defects(cat) == [], f"{name}: pentagon defects")
    expect(verify_pentagon_claim(cat, []) == [], f"{name}: independent pentagon")
    for form in ("direct", "mirror"):
        expect(hexagon_defects(cat, form) == [], f"{name}: {form} hexagon")
        expect(hexagon_defects_independent(cat, form) == [], f"{name}: independent {form} hexagon")
    verify_dimensions(cat, dims)
    return f"{name}: rank {cat.r} over Q(zeta_{cat.K.n}), {len(cat.blocks)} F-blocks, pentagon and both hexagons hold"


def check_field_identities():
    _, _, ising = ising_model()
    K16 = Cyc(16)
    expect(K16.mul(ising["sqrt2"], ising["sqrt2"]) == K16.of(2), "sqrt2^2 = 2")
    _, _, fib = fibonacci_model()
    K10 = Cyc(10)
    expect(K10.mul(fib["phi"], fib["phi"]) == K10.add(fib["phi"], K10.of(1)), "phi^2 = phi + 1")
    expect(K10.mul(fib["phi"], fib["inv"]) == K10.of(1), "phi^-1 = phi - 1")
    return "sqrt 2 in Q(zeta_16), phi and phi^-1 = phi - 1 in Q(zeta_10)"


# ---------------------------------------------------------------- perturbation census
FIB_F11 = [(1, 1, 1, 1, 0, 0, 1, 1, 1), (1, 1, 1, 1, 0, 1, 1, 1, 0),
           (1, 1, 1, 1, 1, 0, 1, 1, 0), (1, 1, 1, 1, 1, 1, 1, 1, 1)]
# The source pins the first three; the other four are pinned here.
FIB_F01 = [(1, 1, 1, 1, 0, 0, 1, 1, 0), (1, 1, 1, 1, 0, 1, 1, 1, 1), (1, 1, 1, 1, 1, 0, 1, 0, 1),
           (1, 1, 1, 1, 1, 0, 1, 1, 0), (1, 1, 1, 1, 1, 1, 0, 0, 1), (1, 1, 1, 1, 1, 1, 0, 1, 0),
           (1, 1, 1, 1, 1, 1, 1, 1, 1)]
FIB_HEX = [(1, 1, 1, 0, 1, 1), (1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 0, 1), (1, 1, 1, 1, 1, 0),
           (1, 1, 1, 1, 1, 1)]
ISING_F22 = [(1, 1, 1, 1, 0, 0, 1, 1, 2), (1, 1, 1, 1, 0, 2, 1, 1, 0), (1, 1, 1, 1, 2, 0, 1, 1, 2),
             (1, 1, 1, 1, 2, 2, 1, 1, 0), (1, 1, 1, 2, 1, 2, 1, 0, 1), (1, 1, 1, 2, 1, 2, 1, 2, 1),
             (1, 1, 2, 1, 1, 0, 2, 2, 1), (1, 1, 2, 1, 1, 2, 0, 2, 1), (1, 2, 1, 1, 1, 1, 2, 0, 2),
             (1, 2, 1, 1, 1, 1, 2, 2, 0), (2, 1, 1, 1, 1, 1, 0, 1, 2), (2, 1, 1, 1, 1, 1, 2, 1, 2)]
ISING_R112 = [(1, 1, 1, 1, 0, 0), (1, 1, 1, 1, 0, 2), (1, 1, 1, 1, 2, 0), (1, 1, 1, 1, 2, 2),
              (1, 2, 1, 0, 1, 2), (1, 2, 1, 2, 1, 0), (2, 1, 1, 0, 1, 1), (2, 1, 1, 2, 1, 1)]
ISING_R121_MIRROR = [(1, 1, 1, 1, 2, 0), (1, 1, 1, 1, 2, 2), (1, 2, 1, 0, 1, 2),
                     (1, 2, 1, 2, 1, 0), (2, 1, 1, 0, 1, 1), (2, 1, 1, 2, 1, 1)]
TORIC_DIRECT = [(1, 2, 2, 1, 3, 3), (1, 3, 2, 0, 2, 3), (2, 1, 2, 1, 3, 0), (2, 3, 2, 3, 1, 0),
                (3, 1, 2, 0, 2, 1), (3, 2, 2, 3, 1, 1)]
TORIC_MIRROR = [(1, 2, 1, 2, 3, 0), (1, 3, 1, 3, 2, 0), (2, 1, 1, 2, 3, 3), (2, 3, 1, 0, 1, 3),
                (3, 1, 1, 3, 2, 2), (3, 2, 1, 0, 1, 2)]


def _with_r(cat, xyz, value):
    R = dict(cat.R)
    R[xyz] = value
    return Category(cat.K, cat.T, cat.f, lambda v: R[v])


def _hex_both(cat):
    out = {}
    for form in ("direct", "mirror"):
        d = hexagon_defects(cat, form)
        expect(d == hexagon_defects_independent(cat, form), f"{form} builder and checker disagree")
        out[form] = d
    return out


def census():
    """Every perturbed fixture, recomputed; returns the lists for the report."""
    rep = {}
    fib, _, fd = fibonacci_model()
    K = fib.K
    c = with_f(fib, (1, 1, 1, 1), 1, 1, fd["inv"])
    d = pentagon_defects(c)
    expect(d == FIB_F11 and verify_pentagon_claim(c, d) == d, f"Fibonacci F[1,1]: {d}")
    expect(all(involves(t, (1, 1, 1, 1), 1, 1) for t in d), "Fibonacci F[1,1] involves")
    rep["fibonacci_F11"] = d
    c = with_f(fib, (1, 1, 1, 1), 0, 1, K.of(2))
    d = pentagon_defects(c)
    expect(d == FIB_F01 and verify_pentagon_claim(c, d) == d,
           f"Fibonacci F[0,1]: {d}")
    expect(all(involves(t, (1, 1, 1, 1), 0, 1) for t in d), "Fibonacci F[0,1] involves")
    rep["fibonacci_F01"] = d
    h = _hex_both(_with_r(fib, (1, 1, 1), fd["z"](-3)))
    expect(sorted(h["direct"]) == FIB_HEX and sorted(h["mirror"]) == FIB_HEX, f"Fibonacci R_t: {h}")
    expect(all(reads_r(t, f, (1, 1, 1)) for f in h for t in h[f]), "Fibonacci R_t reads")
    rep["fibonacci_R_tau"] = h
    h = _hex_both(_with_r(fib, (1, 1, 0), fd["z"](4)))
    expect(sorted(h["direct"]) == FIB_HEX and sorted(h["mirror"]) == FIB_HEX, f"Fibonacci R_1: {h}")
    rep["fibonacci_R_1"] = h

    ising, _, idata = ising_model()
    c = with_f(ising, (1, 1, 1, 1), 2, 2, idata["inv"])
    expect(c.singular == [(1, 1, 1, 1)], "perturbed Ising block not singular")
    d = pentagon_defects(c)
    expect(d == ISING_F22 and verify_pentagon_claim(c, d) == d, f"Ising F: {d}")
    expect(all(involves(t, (1, 1, 1, 1), 2, 2) for t in d), "Ising F involves")
    rep["ising_F22"] = {"defects": d, "singular": c.singular}
    h = _hex_both(_with_r(ising, (1, 1, 2), idata["z"](-3)))
    expect(h["direct"] == ISING_R112 and h["mirror"] == ISING_R112, f"Ising R_psi: {h}")
    rep["ising_R_psi"] = h
    h = _hex_both(_with_r(ising, (1, 2, 1), idata["z"](4)))
    expect(h["direct"] == [] and sorted(h["mirror"]) == ISING_R121_MIRROR, f"Ising R_s_psi: {h}")
    rep["ising_R_sigma_psi"] = h

    toric = models()["toric_code"][0]
    h = _hex_both(_with_r(toric, (1, 2, 3), toric.K.of(1)))
    expect(sorted(h["direct"]) == TORIC_DIRECT and sorted(h["mirror"]) == TORIC_MIRROR, f"toric: {h}")
    rep["toric_R_em"] = h
    tf = models()["three_fermion"][0]
    h = _hex_both(_with_r(tf, (1, 2, 3), k_neg(tf.K, tf.R[(1, 2, 3)])))
    # the same tuples as the toric code: the defects sit where R^{12}_3 enters
    expect(sorted(h["direct"]) == TORIC_DIRECT and sorted(h["mirror"]) == TORIC_MIRROR, f"three-fermion: {h}")
    rep["three_fermion_R_12"] = h
    sem = semion_model()[0]
    for w in (1, -1):
        h = _hex_both(_with_r(sem, (1, 1, 0), sem.K.of(w)))
        expect(h["direct"] == [(1, 1, 1, 1, 0, 0)] and h["mirror"] == [(1, 1, 1, 1, 0, 0)], f"semion {w}: {h}")
        rep[f"semion_R_{w}"] = h
    return rep


def check_census():
    rep = census()
    return f"{len(rep)} perturbed fixtures reproduced; Fibonacci F[0,1] -> 2 gives {rep['fibonacci_F01']}"


# ---------------------------------------------------------------- Verlinde
TORIC_S = [[1, 1, 1, 1], [1, 1, -1, -1], [1, -1, 1, -1], [1, -1, -1, 1]]


def verlinde_defects(T, S, d2):
    r = T.rank
    if len(S) != r or any(len(row) != r for row in S):
        raise Refusal("S-matrix shape does not match the ring")
    S = [[_exact(x) for x in row] for row in S]
    if any(S[0][x] == 0 for x in range(r)):
        raise Refusal("S-matrix first row has a zero")
    d2 = _exact(d2)
    out = []
    for a in range(r):
        for b in range(r):
            for c in range(r):
                v = sum(S[a][x] * S[b][x] * S[c][x] / S[0][x] for x in range(r)) / d2
                if v != T.at(a, b, c):
                    out.append((a, b, c))
    return out


def check_verlinde():
    T = pointed_table([2, 2])[0]
    expect(verlinde_defects(T, TORIC_S, 4) == [], "honest S")
    bad = [list(row) for row in TORIC_S]
    bad[1][2] = 1
    d = verlinde_defects(T, bad, 4)
    expect(len(d) > 0, "perturbed S passes Verlinde")
    return f"toric S~ reproduces the ring; S~[1][2] = 1 gives {len(d)} Verlinde defects"


# ---------------------------------------------------------------- level-2 Turaev-Viro
def s2(a, b=0):
    return (Fraction(a), Fraction(b))


def s2add(x, y):
    return (x[0] + y[0], x[1] + y[1])


def s2sub(x, y):
    return (x[0] - y[0], x[1] - y[1])


def s2mul(x, y):
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def s2div(x, y):
    n = y[0] * y[0] - 2 * y[1] * y[1]
    if n == 0:
        raise Refusal("division by zero in Q(sqrt 2)")
    return s2mul(x, (y[0] / n, -y[1] / n))


SQRT2 = s2(0, 1)


def _sqrt_exact(q):
    """Nonnegative rational square root of q, or None."""
    q = Fraction(q)
    if q < 0:
        return None
    n, d = _isqrt(q.numerator), _isqrt(q.denominator)
    if n is None or d is None:
        return None
    return Fraction(n, d)


def _isqrt(m):
    """The integer square root of m when m is a perfect square, else None."""
    lo, hi = 0, max(1, m)
    while lo <= hi:
        mid = (lo + hi) // 2
        if mid * mid == m:
            return mid
        if mid * mid < m:
            lo = mid + 1
        else:
            hi = mid - 1
    return None


def s2sqrt(x):
    """The square root of the source convention (quadratic.rs sqrt_in): for b = 0 the
    nonnegative rational root or sqrt(a/2) sqrt 2; for b != 0 the root s + v sqrt 2 with
    s > 0, trying (a + r)/2 before (a - r)/2."""
    a, b = x
    if b == 0:
        s = _sqrt_exact(a)
        if s is not None:
            return (s, Fraction(0))
        z = _sqrt_exact(a / 2)
        if z is not None:
            return (Fraction(0), z)
        raise Refusal("no square root in Q(sqrt 2)")
    r = _sqrt_exact(a * a - 2 * b * b)
    if r is None:
        raise Refusal("no square root in Q(sqrt 2)")
    for sr in (r, -r):
        s = _sqrt_exact((a + sr) / 2)
        if s is not None and s != 0:
            return (s, b / (2 * s))
    raise Refusal("no square root in Q(sqrt 2)")


def tv_admissible(a, b, c):
    return (a <= 2 and b <= 2 and c <= 2 and a + b >= c and a + c >= b and b + c >= a
            and (a + b + c) % 2 == 0 and a + b + c <= 4)


def qfactorial(n):
    prev, cur, res = s2(0), s2(1), s2(1)
    for _ in range(n):
        res = s2mul(res, cur)
        prev, cur = cur, s2sub(s2mul(SQRT2, cur), prev)
    return res


def delta_squared(a, b, c):
    num = s2mul(s2mul(qfactorial((a + b - c) // 2), qfactorial((a + c - b) // 2)), qfactorial((b + c - a) // 2))
    return s2div(num, qfactorial((a + b + c) // 2 + 1))


def six_j_radical(a, b, c, d, e, f):
    tri = [(a, b, c), (a, e, f), (d, b, f), (d, e, c)]
    if not all(tv_admissible(*t) for t in tri):
        return s2(0), s2(1)
    pref = s2(1)
    for t in tri:
        pref = s2mul(pref, delta_squared(*t))
    t = [(a + b + c) // 2, (a + e + f) // 2, (d + b + f) // 2, (d + e + c) // 2]
    u = [(a + b + d + e) // 2, (a + c + d + f) // 2, (b + c + e + f) // 2]
    total = s2(0)
    for z in range(max(t), min(u) + 1):
        den = s2(1)
        for v in t:
            den = s2mul(den, qfactorial(z - v))
        for v in u:
            den = s2mul(den, qfactorial(v - z))
        term = s2div(qfactorial(z + 1), den)
        total = s2add(total, term) if z % 2 == 0 else s2sub(total, term)
    return total, pref


def tv_dim(x):
    return s2(1) if x in (0, 2) else SQRT2


def ising_f(a, b, c, d, e, f):
    """[F^{abc}_d]_{ef} of spin_foam.rs: quantum dimensions times the q-Racah symbol, with
    the phase (-1)^((a+b+c+d)/2)."""
    for x in (a, b, c, d, e, f):
        if type(x) is not int or not 0 <= x <= 2:
            raise Refusal(f"label {x!r} outside 0..2")
    if not (tv_admissible(a, b, e) and tv_admissible(e, c, d) and tv_admissible(b, c, f)
            and tv_admissible(a, f, d)):
        return s2(0)
    factor, pref = six_j_radical(a, b, e, c, d, f)
    root = s2sqrt(s2mul(s2mul(tv_dim(e), tv_dim(f)), pref))
    v = s2mul(root, factor)
    return v if ((a + b + c + d) // 2) % 2 == 0 else (-v[0], -v[1])


def tv_table():
    L = range(3)
    return {(a, b, c, d, e, f): ising_f(a, b, c, d, e, f)
            for a in L for b in L for c in L for d in L for e in L for f in L}


def check_tv_level2():
    F = tv_table()
    zero = s2(0)
    d0, d1, d2 = tv_dim(0), tv_dim(1), tv_dim(2)
    expect(s2sub(s2mul(d1, d1), d0) == d2 and s2sub(s2mul(d1, d2), d1) == zero, "level-2 dimensions")
    nonzero = sum(1 for v in F.values() if v != zero)
    expect(nonzero == 36, f"{nonzero} nonzero entries")
    L = range(3)
    blocks = 0
    for a in L:
        for b in L:
            for c in L:
                for d in L:
                    rows = [e for e in L if tv_admissible(a, b, e) and tv_admissible(e, c, d)]
                    if not rows:
                        continue
                    blocks += 1
                    for e in rows:
                        for e2 in rows:
                            s = zero
                            for f in L:
                                s = s2add(s, s2mul(F[(a, b, c, d, e, f)], F[(a, b, c, d, e2, f)]))
                            expect(s == s2(1 if e == e2 else 0), f"orthogonality at {(a, b, c, d, e, e2)}")
    count = 0
    for a in L:
        for b in L:
            for c in L:
                for d in L:
                    for e in L:
                        for p in L:
                            for q in L:
                                for s in L:
                                    for t in L:
                                        lhs = s2mul(F[(p, c, d, e, q, t)], F[(a, b, t, e, p, s)])
                                        rhs = zero
                                        for r in L:
                                            rhs = s2add(rhs, s2mul(s2mul(F[(a, b, c, q, p, r)], F[(a, r, d, e, q, s)]),
                                                                   F[(b, c, d, s, r, t)]))
                                        expect(lhs == rhs, f"TV pentagon at {(a, b, c, d, e, p, q, s, t)}")
                                        count += 1
    expect(count == 19683, "tuple count")
    half = Fraction(1, 2)
    allowed = {s2(0), s2(1), s2(-1), s2(0, half), s2(0, -half)}
    expect(set(F.values()) <= allowed, "values outside 0, +-1, +-sqrt(2)/2")
    unit_legs = [k for k, v in F.items() if 0 in k[:3] and v not in (s2(0), s2(1))]
    expect(unit_legs == [], f"unit-leg entries not 1: {unit_legs}")
    diffs = tv_catalog_differences(F)
    expect(len(diffs) == 6, f"catalog differences {diffs}")
    # d_sigma [F^{sss}_s]_{00} is invariant under gauges that fix the unit vertices.
    cat, dims, _ = ising_model(r=False)
    nu_tv = s2_embed(cat.K, s2mul(SQRT2, F[(1, 1, 1, 1, 0, 0)]))
    nu_cat = cat.K.mul(dims[1], _entry0(cat, (1, 1, 1, 1), 0, 0))
    expect(nu_tv == cat.K.of(-1) and nu_cat == cat.K.of(1), "sigma invariant")
    return (f"36 of 729 nonzero, values in {{0, +-1, +-sqrt(2)/2}}, unit legs 1, {blocks} orthogonal "
            f"blocks, pentagon on {count} tuples; {len(diffs)} entries differ from the catalog Ising F "
            f"{diffs}; d_sigma F^{{sss}}_s[0,0] is -1 here and +1 in the catalog, so the two are not "
            f"related by a unit-fixing gauge")


def s2_embed(K, x):
    """a + b sqrt 2 in Q(zeta_16), with sqrt 2 = zeta_8 + zeta_8^-1."""
    sqrt2 = K.add(zeta(K, 8, 1), zeta(K, 8, -1))
    return K.add(K.of(x[0]), K.mul(K.of(x[1]), sqrt2))


def tv_catalog_differences(F):
    """Entries where ising_f differs from the F-symbols of ising_model(), compared in Q(zeta_16)."""
    cat = ising_model(r=False)[0]
    return [key for key, v in sorted(F.items())
            if s2_embed(cat.K, v) != _entry0(cat, key[:4], key[4], key[5])]


# ================================================================ cases
def _valid_cases():
    ms = models()
    cases = [("ring_laws", check_ring_laws), ("ising_paths", check_ising_paths),
             ("fp_dimensions", check_fp_dimensions), ("field_identities", check_field_identities)]
    cases += [(f"model:{name}", (lambda name=name: check_model(name, ms[name]))) for name in ms]
    cases += [("census", check_census), ("verlinde", check_verlinde), ("tv_level2", check_tv_level2)]
    return cases


def _refusal_cases():
    def float_entry():
        Table(2, [1, 0, 0, 1, 0, 1, 1.0, 0])

    def bool_entry():
        Table(2, [1, 0, 0, 1, 0, 1, True, 0])

    def wrong_shape():
        Table(3, [0] * 26)

    def rank_zero():
        Table(0, [])

    def forged_fib_conjugate():
        p = charpoly(global_matrix(fibonacci_table()))
        verify_largest_root(p, _q(Fraction(5, 2), Fraction(-1, 2), 5), largest_root_interval(p))

    def forged_ising_sigma_one():
        p = charpoly(fusion_matrix(ising_table(), 1))
        verify_largest_root(p, _q(1), largest_root_interval(p))

    def forged_wide_interval():
        p = charpoly(fusion_matrix(ising_table(), 1))
        verify_largest_root(p, _q(0, 1, 2), (Fraction(-3), Fraction(3)))

    def forged_empty_pentagon():
        fib, _, fd = fibonacci_model()
        verify_pentagon_claim(with_f(fib, (1, 1, 1, 1), 1, 1, fd["inv"]), [])

    def forged_short_pentagon():
        fib, _, fd = fibonacci_model()
        verify_pentagon_claim(with_f(fib, (1, 1, 1, 1), 1, 1, fd["inv"]), FIB_F11[:3])

    def braided_on_singular():
        ising, _, idata = ising_model()
        with_f(ising, (1, 1, 1, 1), 2, 2, idata["inv"], r_entry=lambda v: ising.R[v])

    def ising_too_small():
        ising_model(Cyc(8))

    def fib_conjugate_dimension():
        fib, _, fd = fibonacci_model()
        verify_dimensions(fib, [k_one(fib.K), fib.K.sub(k_one(fib.K), fd["phi"])])

    def verlinde_shape():
        verlinde_defects(pointed_table([2, 2])[0], [[1, 0], [0, 1]], 4)

    def tv_label():
        ising_f(3, 0, 0, 0, 0, 0)

    def mirror_form_tamper():
        # the mirror hexagon evaluated with R^{xy} where the form reads R^{yx}
        ising, _, idata = ising_model()
        cat = _with_r(ising, (1, 2, 1), idata["z"](4))
        swapped = Category(cat.K, cat.T, cat.f, lambda v: cat.R[(v[1], v[0], v[2])])
        verify_hexagon_claim(cat, "mirror", hexagon_defects(swapped, "mirror"))

    return [("refusal:float_entry", float_entry), ("refusal:bool_entry", bool_entry),
            ("refusal:wrong_shape", wrong_shape), ("refusal:rank_zero", rank_zero),
            ("refusal:fp_fibonacci_conjugate", forged_fib_conjugate),
            ("refusal:fp_ising_sigma_one", forged_ising_sigma_one),
            ("refusal:fp_interval_two_roots", forged_wide_interval),
            ("refusal:forged_empty_pentagon", forged_empty_pentagon),
            ("refusal:forged_short_pentagon", forged_short_pentagon),
            ("refusal:braided_on_singular_block", braided_on_singular),
            ("refusal:ising_in_q_zeta8", ising_too_small),
            ("refusal:fibonacci_conjugate_dimension", fib_conjugate_dimension),
            ("refusal:verlinde_shape", verlinde_shape),
            ("refusal:tv_label_three", tv_label),
            ("refusal:mirror_form_tamper", mirror_form_tamper)]


def run_cases():
    out = []
    for name, fn in _valid_cases():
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
    args = ap.parse_args(argv)
    results = run_cases()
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
