#!/usr/bin/env python3
"""Exact log forms of entropies, Sturm root isolation, transcendental enclosures beyond the
DER-179 set, and two Neville interval countermodels. Every figure is FINITE_COMPUTATION over
exact Fractions; no float enters a verdict.

Sources (read-only references; reconstructed from the stated claims, nothing is copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_finite_probability/src/log_form.rs (LogForm, `enclosure`, `compare`,
  `shannon_entropy_form`, relative, Renyi, min, joint, conditional and total-correlation forms);
  code/rust/tests/core_finite_probability/entropy_form_laws.rs (the law census; a few cases are
  replayed); code/rust/tests/core_quantum_physics/states_channels_exact_tests.rs (lines 374-605:
  Bell-state values, D(|+> || I/2), the support refusal, the algebraic-spectrum enclosure);
  code/rust/core_kernel/src/elementary.rs (arctan by Euler's series, sin and cos by reduction mod
  pi, arccos, arccosh); code/rust/core_number_theory/src/polynomial.rs (Sturm chain, counts on
  (a, b], isolation with exact rational roots), algebraic_real.rs (golden ratio, x^3 - 2x, the
  plastic number), real_embedding.rs (signs of real elements of Q(zeta_5) under both real
  embeddings); code/rust/tests/core_solvers/test_neville_aitken_enclosure.rs (the interval
  dependency gap) and code/rust/tests/core_wdp/derivation_controls/wdp_appm_m4_remainder.rs,
  wdp_joint_continuum.rs (the node-vanishing remainder).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/python/src/linear_algebra/entropy_dichotomy.py (Yun squarefree factors, Sturm clusters,
  the atanh log interval); code/rust/src/finite_probability/entropy_exact.rs (purity, power
  sums, PURE/MIXED); code/rust/src/qm/entropy_solver.rs and data/entropy_meta.json (exact power
  traces; the transcendence of the entropy of a mixed state is cited from Baker there and is
  not computed or claimed here).

Reused Omega code: the atanh logarithm `ln_point`, `ln_interval`, `sqrt_point`, `exp_point`,
`pi_interval` and `Interval` of scripts/ftc_rational_intervals.py (DER-179); the alternating
sin bracket `sin_point`, the Lipschitz-widened `sin_interval` and the Lagrange-remainder
`verifier_sin_bounds` of scripts/check_po000_replays.py; `neville_at_zero` and its
UNCERTIFIED_EXTRACTION_PROXY label of scripts/check_ftc_neville_extrapolation.py (DER-181).

What is computed.
1. Log forms. ln of a positive rational is the form sum_q v_q ln q over its prime factorisation
   (trial division under an operation budget; exhaustion is a refusal). Entropy forms of rational
   distributions and tables; equality of values is decided as equality of coefficient maps,
   because sum gamma_q ln q = 0 with rational gamma gives prod q^(N gamma_q) = 1 after clearing
   denominators, which forces every gamma_q = 0 by unique factorisation. The independent
   checker `form_value_is_zero` does exactly that integer comparison, without the coefficient
   map test. Order is decided from enclosures of the difference (width <= 2^-bits, built on
   DER-179 `ln_point`) or refused (SignUndecided).
2. Quantum fixtures on supplied commuting spectra: S(Phi+) = 0, I(A:B) = 2 ln 2,
   S(A|B) = -ln 2, D(Phi+ || I/4) = 2 ln 2, D(|+> || I/2) = ln 2 with Klein (D > 0) and data
   processing under rho -> (2/3) rho + (1/3) I/2; D(I/2 || |+>) refused (support); exact power
   traces, purity and the PURE/MIXED decision.
3. Census cases: strict Schur concavity on the (6, 3) grid, the Renyi order
   H_0 >= H_1 >= H_2 >= H_3 >= H_inf on the (6, 3) grid with equality exactly on uniform supports,
   the chain rule H(A, B) = H(A) + sum_a p(a) H(B | A = a) and total correlation zero exactly on
   product tables (all 2x2 and 2x3 weight tables with entries 0..2), Pinsker D >= 2 TV^2 on the
   (4, 3) grid, data processing for two stochastic maps.
4. Sturm root isolation over Q: Sturm chain, distinct real roots on (a, b], Yun squarefree
   factors, exact rational roots by the rational root test, disjoint isolating intervals for the
   irrational ones. `verify_isolation` re-checks a certificate without the builder: exact roots
   by evaluation and divisibility, each interval by a strict sign change of the squarefree part
   at rational endpoints (so at least one root), disjointness, and the total distinct count from
   the Sturm chain (so exactly one each). Fixtures: x^2 - x - 1 (golden ratio), x^3 - 2x (0 and
   +-sqrt 2), x^3 - x - 1 (plastic number), (x - 1/2)^2 (x^2 - 2) (a double root).
5. Q(zeta_5): Psi_5 = x^2 + x - 1, with x^5 - 5x^3 + 5x - 2 = (x - 2)(x^2 + x - 1)^2 exactly (the
   Dickson relation 2cos 5a = D_5(2cos a) at a = 2 pi k / 5), no rational root, its two roots
   enclosing 2cos(2pi/5) and 2cos(4pi/5) (by the cos enclosure of section 6); the element 2t - 1
   has signs (+, -) under the two embeddings and sqrt 5 = 2t + 1, with (2t + 1)^2 = 5 mod Psi_5,
   has signs (+, -).
6. Entropy of an irrational spectrum: rho = [[2/3, 1/6], [1/6, 1/3]] (characteristic polynomial
   x^2 - x + 7/36 by Faddeev-LeVerrier) and a 4x4 block state with a double eigenvalue 1/3; the
   eigenvalues are isolated by Sturm in (0, 1) with Yun multiplicities summing to the dimension,
   and S = sum m (-lambda ln lambda) is enclosed by interval arithmetic over DER-179 `ln_interval`;
   `verify_spectral_entropy` recomputes the characteristic polynomial and the enclosure and
   refuses a claim that does not contain it.
7. Enclosures beyond DER-179, each with an exactly measured width <= 2^-bits: arctan (Euler's
   series arctan x = sum c_k x^(2k+1) / (1+x^2)^(k+1), c_k = prod 2j/(2j+1), tail <= c_n x y^n,
   y = x^2/(1+x^2), and pi/2 - arctan(1/x) beyond 1), sin and cos at a rational point (reduction
   by k pi with pi from DER-179 `pi_interval`, then the alternating bracket `sin_point` of
   scripts/check_po000_replays.py widened by the
   reduction width), arccos x = 2 arctan sqrt((1-x)/(1+x)) and arccosh x = ln(x + sqrt(x^2-1))
   with DER-179 `sqrt_point` and `ln_point`. Cross-checked against independent forward routes:
   4 arctan 1 against `pi_interval` and the published digits of pi, tan(arctan x) = x,
   cos(arccos x) = x, cosh(arccosh x) = x with DER-179 `exp_point`, sin^2 + cos^2 = 1, and the
   scripts/check_po000_replays.py `verifier_sin_bounds`
   Lagrange-remainder sin bound at x = 50.
8. Neville countermodels (they sharpen DER-181, whose script is not changed): nodes 0, 2, 1 with
   samples in [-1, 1], evaluated at 3: recursive interval Neville gives [-13, 13], the tight
   Lagrange enclosure sum |L_i(3)| = 1 + 3 + 3 gives [-7, 7]; all 8 corners lie in both; the
   target 10 lies in the recursive box and the Lagrange replay refuses it. Nodes 1/16, 1/36, 1/64
   (lengths 4, 6, 8 with p = 2): DER-181 weights (4/15, -81/35, 64/21), moments (1, 0, 0),
   sum |w| = 197/35; H(x) = (x - 1/16)(x - 1/36)(x - 1/64) vanishes at the nodes and
   H(0) = -1/36864, so two data sets with equal samples extrapolate to equal values while their
   values at 0 differ: samples do not bound the remainder. The traces (912, 33012, 973824)
   extrapolate to 20241820/7, an UNCERTIFIED_EXTRACTION_PROXY value (the source's module comment
   gives 99562368/35; its own test asserts 20241820/7, which is the value of sum w_i Z(L_i)).

Not checked: from the source census, H(B | A) = 0 exactly when B is a function of A, the
mutual information under local stochastic maps (only D is checked under maps), H_4 in the Renyi
chain (it stops at H_3, then H_inf), and T-transform chains; any real-valued theorem (Shannon
coding, OWE-59), Baker's theorem, the general
census grids of the source beyond the cases named, Psi_n for n other than 5, range enclosures of
sin and cos over intervals, the general Sturm theorem (it rests on the intermediate value
theorem, which is cited).

Usage: python3 scripts/check_log_form_enclosures.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import sys
from fractions import Fraction as F
from math import factorial, gcd, isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "scripts"))
import ftc_rational_intervals as ri  # noqa: E402  (DER-179 enclosures)


def _load(name, rel):
    spec = importlib.util.spec_from_file_location(name, ROOT / rel)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_po = _load("po000_replays_logform", "scripts/check_po000_replays.py")
_nev = _load("ftc_neville_logform", "scripts/check_ftc_neville_extrapolation.py")

LABEL = "FINITE_COMPUTATION"
MAX_BITS = 128
FACTOR_BUDGET = 10 ** 6


class Refusal(Exception):
    """An input or a certificate was rejected."""


class CheckFailure(Exception):
    """A valid control did not produce the expected value."""


def need(cond, msg):
    if not cond:
        raise CheckFailure(msg)


def q(x, name="value"):
    """Exact rational; floats, bools and strings are refused."""
    if isinstance(x, bool) or isinstance(x, float):
        raise Refusal(f"{name}: {type(x).__name__} is not exact")
    if isinstance(x, (int, F)):
        return F(x)
    raise Refusal(f"{name}: {x!r} is not an exact rational")


def check_bits(bits):
    if type(bits) is not int or not 0 <= bits <= MAX_BITS:
        raise Refusal(f"precision must be an int in 0..{MAX_BITS}, got {bits!r}")
    return bits


# ======================================================================= 1. log forms
def factor(n, budget=FACTOR_BUDGET):
    """Prime factorisation of an int n >= 1 by trial division; refuses when the operation
    budget ends before the cofactor is decided."""
    if type(n) is not int or n < 1:
        raise Refusal(f"factor needs an int >= 1, got {n!r}")
    out, d, ops = {}, 2, 0
    while d * d <= n:
        ops += 1
        if ops > budget:
            raise Refusal(f"factorisation budget {budget} exhausted")
        while n % d == 0:
            out[d] = out.get(d, 0) + 1
            n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        out[n] = out.get(n, 0) + 1
    return out


def is_prime(p):
    """Independent primality test by trial division (used by the checker only)."""
    return type(p) is int and p >= 2 and all(p % d for d in range(2, isqrt(p) + 1))


def lf(terms):
    """Canonical form: drop zero coefficients."""
    return {p: c for p, c in terms.items() if c != 0}


def lf_add(a, b):
    out = dict(a)
    for p, c in b.items():
        out[p] = out.get(p, F(0)) + c
    return lf(out)


def lf_scale(a, k):
    return lf({p: c * k for p, c in a.items()})


def lf_sub(a, b):
    return lf_add(a, lf_scale(b, -1))


def ln_rational(x, budget=FACTOR_BUDGET):
    x = q(x, "argument")
    if x <= 0:
        raise Refusal("the logarithm of a non-positive number is undefined")
    num, den = factor(x.numerator, budget), factor(x.denominator, budget)
    return lf_sub({p: F(e) for p, e in num.items()}, {p: F(e) for p, e in den.items()})


def distribution(p):
    p = [q(v, "mass") for v in p]
    if not p or any(v < 0 for v in p) or sum(p) != 1:
        raise Refusal("a distribution needs nonnegative exact masses summing to 1")
    return p


def shannon(p):
    out = {}
    for m in distribution(p):
        if m > 0:
            out = lf_sub(out, lf_scale(ln_rational(m), m))
    return out


def relative(p, r):
    p, r = distribution(p), distribution(r)
    if len(p) != len(r):
        raise Refusal("distributions of different sizes")
    out = {}
    for i, (a, b) in enumerate(zip(p, r)):
        if a == 0:
            continue
        if b == 0:
            raise Refusal(f"relative entropy is infinite: q_{i} = 0 < p_{i}")
        out = lf_add(out, lf_scale(ln_rational(a / b), a))
    return out


def renyi(p, alpha):
    p = distribution(p)
    if type(alpha) is not int or alpha < 0:
        raise Refusal("Renyi order must be an int >= 0")
    if alpha == 0:
        return ln_rational(sum(1 for m in p if m > 0))
    if alpha == 1:
        return shannon(p)
    return lf_scale(ln_rational(sum(m ** alpha for m in p)), F(1, 1 - alpha))


def min_entropy(p):
    return lf_scale(ln_rational(max(distribution(p))), -1)


def table(w):
    rows = [[q(v, "weight") for v in r] for r in w]
    if not rows or any(len(r) != len(rows[0]) for r in rows) or any(v < 0 for r in rows for v in r):
        raise Refusal("a table needs a rectangle of nonnegative weights")
    tot = sum(map(sum, rows))
    if tot == 0:
        raise Refusal("a table needs positive total weight")
    return [[v / tot for v in r] for r in rows]


def joint_entropy(w):
    return shannon([v for r in table(w) for v in r])


def marginals(w):
    t = table(w)
    return [sum(r) for r in t], [sum(col) for col in zip(*t)]


def conditional_entropy(w):
    return lf_sub(joint_entropy(w), shannon(marginals(w)[0]))


def total_correlation(w):
    a, b = marginals(w)
    return lf_sub(lf_add(shannon(a), shannon(b)), joint_entropy(w))


_LN_CACHE = {}


def ln_prime(p, wbits):
    """[lo, hi] containing ln p, width <= 2^-wbits, from DER-179 ln_point (atanh series with
    range reduction by powers of two). The order is doubled until the width is reached."""
    key = (p, wbits)
    if key in _LN_CACHE:
        return _LN_CACHE[key]
    order = 8
    while order <= 1024:
        lo, hi = ri.ln_point(F(p), order)
        if hi - lo <= F(1, 2 ** wbits):
            _LN_CACHE[key] = (lo, hi)
            return lo, hi
        order *= 2
    raise Refusal(f"ln {p} not enclosed to 2^-{wbits}")


def enclosure(form, bits):
    """[lo, hi] containing sum gamma_q ln q with hi - lo <= 2^-bits. Each ln q is enclosed to
    2^-(bits + g + 1) with 2^g > sum |gamma|, the sum is rounded outward to 2^-(bits + 2)."""
    bits = check_bits(bits)
    if not form:
        return F(0), F(0)
    g = int(sum(abs(c) for c in form.values())).bit_length() + 1
    if bits + g + 1 > 150:
        raise Refusal("coefficients too large for the 2^-160 grid of ln_point")
    lo = hi = F(0)
    for p, c in form.items():
        a, b = ln_prime(p, bits + g + 1)
        lo, hi = (lo + c * a, hi + c * b) if c > 0 else (lo + c * b, hi + c * a)
    scale = 2 ** (bits + 2)
    lo = F((lo.numerator * scale) // lo.denominator, scale)
    hi = F(-((-hi.numerator * scale) // hi.denominator), scale)
    if hi - lo > F(1, 2 ** bits):
        raise CheckFailure("enclosure wider than promised")
    return lo, hi


def compare(a, b, max_bits=64):
    """-1, 0, 1 for the order of the values; equal forms are equal without real arithmetic;
    otherwise the difference is enclosed at 16, 32, ... bits up to max_bits, then refused."""
    max_bits = check_bits(max_bits)
    if a == b:
        return 0
    d, bits = lf_sub(a, b), min(16, max_bits)
    while True:
        lo, hi = enclosure(d, bits)
        if lo > 0:
            return 1
        if hi < 0:
            return -1
        if bits >= max_bits:
            raise Refusal(f"SignUndecided at {bits} bits")
        bits = min(2 * bits, max_bits)


def compare_rational(form, c, max_bits=64):
    """Order of the value of `form` against a rational c, by enclosure, or refused."""
    c, bits = q(c, "constant"), min(16, check_bits(max_bits))
    if not form and c == 0:
        return 0
    while True:
        lo, hi = enclosure(form, bits)
        if lo > c:
            return 1
        if hi < c:
            return -1
        if bits >= max_bits:
            raise Refusal(f"SignUndecided at {bits} bits")
        bits = min(2 * bits, max_bits)


def form_value_is_zero(form):
    """Independent decision of sum gamma_q ln q = 0: clear denominators by N and compare the
    integers prod_{gamma > 0} q^(N gamma) and prod_{gamma < 0} q^(-N gamma). Every key must be
    prime (checked by trial division), else the argument does not apply."""
    for p in form:
        if not is_prime(p):
            raise Refusal(f"form key {p} is not prime")
    n = 1
    for c in form.values():
        c = q(c, "coefficient")
        n = n * c.denominator // gcd(n, c.denominator)
    num = den = 1
    for p, c in form.items():
        e = int(c * n)
        if e > 0:
            num *= p ** e
        else:
            den *= p ** (-e)
    return num == den


def spectrum_traces(spec, kmax=4):
    """Exact power traces tr rho^k of a supplied rational spectrum, purity and PURE/MIXED."""
    spec = distribution(spec)
    traces = [sum(v ** k for v in spec) for k in range(1, kmax + 1)]
    return {"traces": traces, "purity": traces[1], "verdict": "PURE" if traces[1] == 1 else "MIXED"}


# ======================================================================= 2. polynomials
def ptrim(p):
    p = [q(c, "coefficient") for c in p]
    while p and p[-1] == 0:
        p.pop()
    return p


def peval(p, x):
    acc = F(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def pderiv(p):
    return ptrim([i * c for i, c in enumerate(p)][1:])


def pmul(a, b):
    if not a or not b:
        return []
    out = [F(0)] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        for j, y in enumerate(b):
            out[i + j] += x * y
    return ptrim(out)


def pdivmod(a, b):
    a, b = ptrim(a), ptrim(b)
    if not b:
        raise Refusal("division by the zero polynomial")
    quo = [F(0)] * max(len(a) - len(b) + 1, 1)
    r = list(a)
    while len(r) >= len(b) and r:
        c = r[-1] / b[-1]
        k = len(r) - len(b)
        quo[k] = c
        for i, y in enumerate(b):
            r[i + k] -= c * y
        r = ptrim(r)
    return ptrim(quo), r


def pmonic(p):
    p = ptrim(p)
    return [c / p[-1] for c in p] if p else p


def pgcd(a, b):
    a, b = ptrim(a), ptrim(b)
    while b:
        a, b = b, pdivmod(a, b)[1]
    return pmonic(a)


def squarefree_part(p):
    return pmonic(pdivmod(p, pgcd(p, pderiv(p)))[0])


def yun(p):
    """Yun's squarefree decomposition: [(factor, multiplicity)], factors monic, product = p."""
    p = pmonic(p)
    if len(p) < 2:
        raise Refusal("Yun needs a polynomial of degree >= 1")
    rep = pgcd(p, pderiv(p))
    rem = pmonic(pdivmod(p, rep)[0])
    m, out = 1, []
    while len(rem) > 1:
        shared = pgcd(rem, rep)
        fac = pmonic(pdivmod(rem, shared)[0])
        if len(fac) > 1:
            out.append((fac, m))
        rem, rep, m = shared, pmonic(pdivmod(rep, shared)[0]), m + 1
    prod = [F(1)]
    for fac, k in out:
        for _ in range(k):
            prod = pmul(prod, fac)
    if prod != p:
        raise CheckFailure("Yun factors do not multiply back")
    return out


def sturm_chain(p):
    p = ptrim(p)
    if not p:
        raise Refusal("Sturm chain of the zero polynomial")
    chain = [p, pderiv(p)]
    while chain[-1]:
        r = pdivmod(chain[-2], chain[-1])[1]
        if not r:
            break
        chain.append([-c for c in r])
    return [c for c in chain if c]


def variations(chain, x):
    signs = [v > 0 for v in (peval(c, x) for c in chain) if v != 0]
    return sum(1 for s, t in zip(signs, signs[1:]) if s != t)


def count_in(p, a, b):
    """Distinct real roots of p in (a, b] (Sturm)."""
    a, b = q(a, "a"), q(b, "b")
    if a > b:
        raise Refusal("reversed interval")
    ch = sturm_chain(p)
    return variations(ch, a) - variations(ch, b)


def cauchy_bound(p):
    p = ptrim(p)
    return 1 + max((abs(c / p[-1]) for c in p[:-1]), default=F(0))


def rational_roots(p):
    """Rational roots of p by the rational root test on its primitive integer multiple."""
    p = ptrim(p)
    den = 1
    for c in p:
        den = den * c.denominator // gcd(den, c.denominator)
    ip = [int(c * den) for c in p]
    shift = next(i for i, c in enumerate(ip) if c != 0)
    roots = {F(0)} if shift else set()
    ip = ip[shift:]
    if len(ip) < 2:
        return sorted(roots)
    a0, an = abs(ip[0]), abs(ip[-1])
    if max(a0, an) > 10 ** 6:
        raise Refusal("rational root test: coefficients above the divisor budget")
    divs = lambda n: [d for d in range(1, n + 1) if n % d == 0]  # noqa: E731
    for u in divs(a0):
        for v in divs(an):
            for s in (1, -1):
                if peval(p, F(s * u, v)) == 0:
                    roots.add(F(s * u, v))
    return sorted(roots)


def isolate(p, width=F(1, 2 ** 10)):
    """Every distinct real root of p, ascending, with its Yun multiplicity: ("exact", r, m) or
    ("interval", (lo, hi), m) with hi - lo <= width, holding exactly one root of the squarefree
    part s and no rational root of s, so that s changes sign strictly at its endpoints."""
    p = ptrim(p)
    if not p:
        raise Refusal("the zero polynomial has every number as a root")
    factors = yun(p)
    s = squarefree_part(p)
    rats = rational_roots(s)
    out, rest = [], s
    for r in rats:
        out.append(("exact", r, next(m for fac, m in factors if peval(fac, r) == 0)))
        rest = pdivmod(rest, [-r, F(1)])[0]
    if len(rest) >= 2:
        ch, b = sturm_chain(rest), cauchy_bound(s)
        stack = [(-b, b)]
        while stack:
            lo, hi = stack.pop()
            n = variations(ch, lo) - variations(ch, hi)
            if n == 0:
                continue
            if n == 1 and hi - lo <= width and not any(lo <= r <= hi for r in rats):
                m = [m for fac, m in factors if count_in(fac, lo, hi) == 1]
                if len(m) != 1:
                    raise CheckFailure("no single Yun factor owns the root")
                out.append(("interval", (lo, hi), m[0]))
                continue
            mid, t = (lo + hi) / 2, 3
            while peval(s, mid) == 0:
                mid, t = lo + (hi - lo) / t, t + 1
            stack += [(lo, mid), (mid, hi)]
    return sorted(out, key=lambda r: r[1] if r[0] == "exact" else r[1][0])


def refine(p, lo, hi, width):
    """Bisect an isolating interval of a simple root of the squarefree part until width."""
    s = squarefree_part(p)
    a, b = peval(s, lo), peval(s, hi)
    if a == 0 or b == 0 or (a > 0) == (b > 0):
        raise Refusal("not an isolating interval with a sign change")
    while hi - lo > width:
        mid = (lo + hi) / 2
        v = peval(s, mid)
        if v == 0:
            return mid, mid
        if (v > 0) == (a > 0):
            lo, a = mid, v
        else:
            hi = mid
    return lo, hi


def verify_isolation(p, cert):
    """Re-check a root certificate without the builder (see the module docstring)."""
    p = ptrim(p)
    s = squarefree_part(p)
    spans = []
    for kind, loc, m in cert:
        if type(m) is not int or m < 1:
            raise Refusal("multiplicity must be an int >= 1")
        if kind == "exact":
            r = q(loc, "root")
            fac = [F(1)]
            for _ in range(m):
                fac = pmul(fac, [-r, F(1)])
            if pdivmod(p, fac)[1] or not pdivmod(p, pmul(fac, [-r, F(1)]))[1]:
                raise Refusal(f"{r} is not a root of multiplicity {m}")
            spans.append((r, r))
        elif kind == "interval":
            lo, hi = q(loc[0], "lo"), q(loc[1], "hi")
            a, b = peval(s, lo), peval(s, hi)
            if not lo < hi or a == 0 or b == 0 or (a > 0) == (b > 0):
                raise Refusal(f"[{lo}, {hi}] has no strict sign change")
            # multiplicity m: the root is a root of p^(k) for k < m and not of p^(m), so
            # gcd(p, p^(m-1)) has one root in (lo, hi] and gcd(p, p^(m)) has none
            dk = p
            for _ in range(m - 1):
                dk = pderiv(dk)
            if not dk or count_in(pgcd(p, dk), lo, hi) != 1:
                raise Refusal(f"the root in [{lo}, {hi}] does not have multiplicity >= {m}")
            dm = pderiv(dk)
            if dm and len(pgcd(p, dm)) > 1 and count_in(pgcd(p, dm), lo, hi) != 0:
                raise Refusal(f"the root in [{lo}, {hi}] has multiplicity above {m}")
            spans.append((lo, hi))
        else:
            raise Refusal(f"unknown root kind {kind!r}")
    spans.sort()
    for (_, h1), (l2, _) in zip(spans, spans[1:]):
        if not h1 < l2:
            raise Refusal("root locations overlap")
    b = cauchy_bound(s)
    if count_in(s, -b, b) != len(cert):
        raise Refusal("the certificate does not list every distinct real root")
    return True


def density(mat):
    """Refuse anything but a square symmetric rational matrix with trace 1 that is positive
    semidefinite (symmetric elimination: a negative pivot, or a zero pivot with a nonzero row,
    refuses)."""
    if not isinstance(mat, list) or not mat or any(not isinstance(r, list) or len(r) != len(mat) for r in mat):
        raise Refusal("a density must be a square matrix")
    A = [[q(v, "entry") for v in r] for r in mat]
    n = len(A)
    if any(A[i][j] != A[j][i] for i in range(n) for j in range(n)):
        raise Refusal("a density must be symmetric")
    if sum(A[i][i] for i in range(n)) != 1:
        raise Refusal("a density must have trace 1")
    M = [row[:] for row in A]
    while M:
        piv = M[0][0]
        if piv < 0:
            raise Refusal("not positive semidefinite (negative pivot)")
        if piv == 0:
            if any(v != 0 for v in M[0]):
                raise Refusal("not positive semidefinite (zero pivot with a nonzero row)")
            M = [r[1:] for r in M[1:]]
            continue
        M = [[M[i][j] - M[i][0] * M[0][j] / piv for j in range(1, len(M))] for i in range(1, len(M))]
    return A


def det(mat):
    """Determinant by exact Gaussian elimination with row swaps."""
    M = [row[:] for row in mat]
    n, d = len(M), F(1)
    for c in range(n):
        r = next((i for i in range(c, n) if M[i][c] != 0), None)
        if r is None:
            return F(0)
        if r != c:
            M[c], M[r] = M[r], M[c]
            d = -d
        d *= M[c][c]
        for i in range(c + 1, n):
            f = M[i][c] / M[c][c]
            M[i] = [x - f * y for x, y in zip(M[i], M[c])]
    return d


def charpoly(mat):
    """det(x I - A) by Faddeev-LeVerrier, coefficients lowest first."""
    n = len(mat)
    A = [[q(v, "entry") for v in row] for row in mat]
    if any(len(r) != n for r in A):
        raise Refusal("square matrix required")
    coeffs = [F(0)] * n + [F(1)]
    M = [[F(0)] * n for _ in range(n)]
    for k in range(1, n + 1):
        M = [[sum(A[i][t] * M[t][j] for t in range(n)) + (coeffs[n - k + 1] if i == j else 0)
              for j in range(n)] for i in range(n)]
        AM = [[sum(A[i][t] * M[t][j] for t in range(n)) for j in range(n)] for i in range(n)]
        coeffs[n - k] = -sum(AM[i][i] for i in range(n)) / k
    return coeffs


# ======================================================================= 3. spectral entropy
def _neg_xlnx(lo, hi, order=40):
    """-x ln x on [lo, hi] inside (0, 1): x in [lo, hi] and -ln x in [-ln hi, -ln lo], both >= 0."""
    ln = ri.ln_interval(ri.Interval(lo, hi), order)
    return ri.Interval(lo, hi) * ri.Interval(-ln.hi, -ln.lo)


def spectral_entropy(mat, bits):
    """Certificate {charpoly, roots, entropy} with entropy width <= 2^-bits, for a symmetric
    rational density (eigenvalues real in [0, 1], checked by the census)."""
    bits = check_bits(bits)
    if bits > 40:
        raise Refusal("spectral entropy precision above 40 bits is not offered")
    density(mat)
    cp = charpoly(mat)
    roots = isolate(cp, F(1, 4))
    width = F(1, 2 ** (bits + 6))
    order = bits + 10
    while True:
        cert_roots, total = [], ri.Interval(0)
        for kind, loc, m in roots:
            if kind == "exact":
                r = loc
                if not 0 <= r <= 1:
                    raise Refusal("eigenvalue outside [0, 1]")
                term = ri.Interval(0) if r in (0, 1) else _neg_xlnx(r, r, order)
            else:
                lo, hi = refine(cp, *loc, width)
                if not 0 < lo < hi < 1:
                    raise Refusal("eigenvalue outside (0, 1)")
                loc = (lo, hi)
                term = _neg_xlnx(lo, hi, order)
            cert_roots.append((kind, loc, m))
            total = total + term * m
        if total.width <= F(1, 2 ** bits):
            break
        width, order = width / 16, order + 10
        if width < F(1, 2 ** 80):
            raise Refusal("spectral entropy width not reached")
    if sum(m for _, _, m in cert_roots) != len(mat):
        raise Refusal("multiplicities do not sum to the dimension")
    return {"matrix": mat, "charpoly": cp, "roots": cert_roots, "entropy": (total.lo, total.hi)}


def verify_spectral_entropy(c):
    """Recompute the characteristic polynomial, re-verify the root certificate, require every
    root in [0, 1] with multiplicities summing to the dimension, recompute the enclosure from the
    certified locations with DER-179 ln_interval at a fixed order, and refuse a claim that does
    not contain it."""
    A = density(c["matrix"])
    cp = charpoly(A)
    if cp != [q(v) for v in c["charpoly"]]:
        raise Refusal("forged characteristic polynomial")
    n = len(A)
    for x in range(n + 1):  # second route: det(x I - A) at n + 1 points fixes a monic degree-n polynomial
        if det([[(x if i == j else 0) - A[i][j] for j in range(n)] for i in range(n)]) != peval(cp, F(x)):
            raise Refusal("characteristic polynomial disagrees with det(x I - A)")
    verify_isolation(cp, c["roots"])
    if sum(m for _, _, m in c["roots"]) != len(c["matrix"]):
        raise Refusal("multiplicities do not sum to the dimension")
    total = ri.Interval(0)
    for kind, loc, m in c["roots"]:
        lo, hi = (loc, loc) if kind == "exact" else loc
        if not 0 <= lo <= hi <= 1:
            raise Refusal("eigenvalue outside [0, 1]")
        if kind == "interval" and lo == 0:
            raise Refusal("an interval eigenvalue needs lo > 0 (an eigenvalue 0 is an exact root)")
        if lo == hi and lo in (0, 1):
            continue
        ln = ri.ln_interval(ri.Interval(lo, hi), 60)
        total = total + ri.Interval(lo, hi) * ri.Interval(-ln.hi, -ln.lo) * m
    lo, hi = (q(v, "entropy bound") for v in c["entropy"])
    if not (lo <= total.lo and total.hi <= hi):
        raise Refusal("forged entropy enclosure: it does not contain the recomputed one")
    return lo, hi


# ======================================================================= 4. enclosures
def _arctan_unit(x, wbits):
    """Euler's series for 0 <= x <= 1: [S_n, S_n + c_n x y^n] once c_n x y^n <= 2^-wbits."""
    y, scale = x * x / (1 + x * x), x / (1 + x * x)
    c, pw, s, tol = F(1), F(1), F(0), F(1, 2 ** wbits)
    for n in range(4 * wbits + 8):
        tail = c * x * pw
        if tail <= tol:
            return s, s + tail
        s += c * scale * pw
        c, pw = c * (2 * n + 2) / (2 * n + 3), pw * y
    raise CheckFailure("arctan series did not reach its tolerance")


def _pi(wbits):
    """DER-179 pi_interval with enough Machin terms for width <= 2^-wbits."""
    terms = 4
    while True:
        p = ri.pi_interval(terms)
        if p.width <= F(1, 2 ** wbits):
            return p
        terms *= 2


def arctan(x, bits):
    x, bits = q(x, "x"), check_bits(bits)
    if x == 0:
        return F(0), F(0)
    m = abs(x)
    if m <= 1:
        lo, hi = _arctan_unit(m, bits + 1)
    else:
        p = _pi(bits + 3)
        a, b = _arctan_unit(1 / m, bits + 2)
        lo, hi = p.lo / 2 - b, p.hi / 2 - a
    return (lo, hi) if x > 0 else (-hi, -lo)


def _trig(x, bits, shift):
    """sin(x + shift * pi/2) for shift in {0, 1}: reduce by k pi to |y| <= 2, then the check_po000_replays
    alternating bracket on [y_lo, y_hi] widened by y_hi - y_lo (Lipschitz)."""
    x, bits = q(x, "x"), check_bits(bits)
    if abs(x) > 2 ** 20:
        raise Refusal("trig argument above 2^20 is not reduced here")
    mag = int(abs(x)).bit_length() + 2
    order = 12
    while order <= 512:
        p = _pi(bits + mag + 4)
        y = ri.Interval(x) + (p * F(shift, 2))
        k = round(y.midpoint / p.midpoint)
        y = y - p * k
        if not (-4 <= y.lo and y.hi <= 4):
            raise CheckFailure("reduction left |y| > 4")
        a, b = _po.sin_interval(y.lo, y.hi, order)
        lo, hi = (a, b) if k % 2 == 0 else (-b, -a)
        if hi - lo <= F(1, 2 ** bits):
            return max(lo, F(-1)), min(hi, F(1))
        order *= 2
    raise Refusal("trig enclosure did not reach its width")


def sin_enc(x, bits):
    return _trig(x, bits, 0)


def cos_enc(x, bits):
    return _trig(x, bits, 1)


def _sqrt_enc(v, wbits):
    steps = 8
    while steps <= 256:
        lo, hi = ri.sqrt_point(v, steps)
        if hi - lo <= F(1, 2 ** wbits):
            return lo, hi
        steps *= 2
    raise Refusal("sqrt enclosure did not reach its width")


def arccos(x, bits):
    x, bits = q(x, "x"), check_bits(bits)
    if abs(x) > 1:
        raise Refusal("arccos needs -1 <= x <= 1")
    if x == 1:
        return F(0), F(0)
    if x == -1:
        p = _pi(bits)
        return p.lo, p.hi
    slo, shi = _sqrt_enc((1 - x) / (1 + x), bits + 3)
    return 2 * arctan(slo, bits + 3)[0], 2 * arctan(shi, bits + 3)[1]


def arccosh(x, bits):
    x, bits = q(x, "x"), check_bits(bits)
    if x < 1:
        raise Refusal("arccosh needs x >= 1")
    if x == 1:
        return F(0), F(0)
    slo, shi = _sqrt_enc(x * x - 1, bits + 3)
    order = 16
    while order <= 1024:
        lo, hi = ri.ln_point(x + slo, order)[0], ri.ln_point(x + shi, order)[1]
        if hi - lo <= F(1, 2 ** bits):
            return lo, hi
        order *= 2
    raise Refusal("arccosh enclosure did not reach its width")


PI_DIGITS = F(314159265358979323846264338327950288419716939937510, 10 ** 50)
LN_REF = {
    2: F(6931471805599453094172321214581765680755, 10 ** 40),
    3: F(10986122886681096913952452369225257046475, 10 ** 40),
    5: F(16094379124341003746007593332261876395256, 10 ** 40),
    7: F(19459101490553133051053527434431797296371, 10 ** 40),
}


# ======================================================================= 5. Neville
def neville_interval(nodes, boxes, x):
    """Recursive interval Neville: P_{i..j} = ((x - x_i) P_{i+1..j} - (x - x_j) P_{i..j-1}) / (x_j - x_i)."""
    col = [ri.Interval(*b) for b in boxes]
    n = len(nodes)
    for k in range(1, n):
        col = [((col[i + 1] * (x - nodes[i])) - (col[i] * (x - nodes[i + k]))) / (nodes[i + k] - nodes[i])
               for i in range(n - k)]
    return col[0]


def lagrange_weights(nodes, x):
    out = []
    for i, xi in enumerate(nodes):
        w = F(1)
        for j, xj in enumerate(nodes):
            if j != i:
                w *= (x - xj) / (xi - xj)
        out.append(w)
    return out


def lagrange_replay(nodes, boxes, x, target):
    """The tight enclosure sum_i L_i(x) [a_i, b_i]; a target outside it is refused."""
    ws = lagrange_weights(nodes, x)
    lo = sum(w * (a if w > 0 else b) for w, (a, b) in zip(ws, boxes))
    hi = sum(w * (b if w > 0 else a) for w, (a, b) in zip(ws, boxes))
    if not lo <= q(target, "target") <= hi:
        raise Refusal(f"target {target} is not in the tight enclosure [{lo}, {hi}]")
    return lo, hi


# ======================================================================= cases
def grid(total, parts):
    out = []
    for cut in itertools.combinations(range(total + parts - 1), parts - 1):
        prev, comp = -1, []
        for c in cut + (total + parts - 1,):
            comp.append(c - prev - 1)
            prev = c
        out.append([F(v, total) for v in comp])
    return out


def majorizes(p, r):
    a, b = sorted(p, reverse=True), sorted(r, reverse=True)
    pa = pb = F(0)
    for x, y in zip(a, b):
        pa, pb = pa + x, pb + y
        if pa < pb:
            return False
    return True


def tables(r, c, top=2):
    for vals in itertools.product(range(top + 1), repeat=r * c):
        if sum(vals):
            yield [list(vals[i * c:(i + 1) * c]) for i in range(r)]


def _valid_cases():
    ln2, ln3 = ln_rational(2), ln_rational(3)

    def forms_exact():
        need(shannon([F(3, 4), F(1, 4)]) == lf_sub(lf_scale(ln2, 2), lf_scale(ln3, F(3, 4))),
             "S(3/4, 1/4) = 2 ln 2 - (3/4) ln 3")
        need(ln_rational(6) == lf_add(ln2, ln3) and ln_rational(F(9, 4)) == lf_sub(lf_scale(ln3, 2), lf_scale(ln2, 2)),
             "ln 6 = ln 2 + ln 3, ln 9/4 = 2 ln 3 - 2 ln 2")
        need(ln_rational(F(18, 8)) == ln_rational(F(9, 4)), "unreduced spelling, same form")
        need(factor(360) == {2: 3, 3: 2, 5: 1} and factor(1001) == {7: 1, 11: 1, 13: 1}, "factorisations")
        need(factor(3 * 1000003) == {3: 1, 1000003: 1}, "3 * 1000003")
        need(shannon([1, 0, 0]) == {} and shannon([F(1, 2), F(1, 2)]) == ln2, "deterministic 0, fair coin ln 2")
        return "S(3/4,1/4) = 2 ln 2 - 3/4 ln 3; ln 6, ln 9/4 split; 3 * 1000003 factored; S(point) = 0"

    def independence_route():
        n = 0
        for a in range(1, 41):
            for b in range(1, 41):
                fa, fb = ln_rational(a), ln_rational(b)
                need((fa == fb) == form_value_is_zero(lf_sub(fa, fb)), f"ln {a} vs ln {b}")
                n += 1
        need(not form_value_is_zero(shannon([F(3, 4), F(1, 4)])), "S(3/4,1/4) != 0")
        need(form_value_is_zero(lf_sub(joint_entropy([[1, 1], [1, 1]]), lf_scale(ln2, 2))), "H(uniform 2x2) = 2 ln 2")
        return f"coefficient-map equality agrees with the integer route on {n} pairs ln a - ln b"

    def ln_digits():
        for p, ref in LN_REF.items():
            lo, hi = enclosure({p: F(1)}, 100)
            need(lo <= ref + F(1, 10 ** 40) and hi >= ref - F(1, 10 ** 40) and hi - lo <= F(1, 2 ** 100),
                 f"ln {p} at 100 bits")
        for n in range(2, 201):
            a, b = ri.ln_point(F(n), 40)
            c, d = enclosure(ln_rational(n), 64)
            need(not (b < c or d < a), f"two routes to ln {n} meet")
        lo, hi = enclosure(lf_sub(lf_scale(ln2, 10 ** 6), lf_scale(ln3, 7 * 10 ** 5)), 60)
        v = LN_REF[2] * 10 ** 6 - LN_REF[3] * 7 * 10 ** 5
        need(hi - lo <= F(1, 2 ** 60) and lo - F(1, 10 ** 30) <= v <= hi + F(1, 10 ** 30), "large coefficients")
        return "ln 2, 3, 5, 7 contain the 40-digit references at 100 bits; ln n by two routes, n <= 200"

    def ordering():
        L = ln_rational
        need(compare(L(6), L(5)) == 1 and compare(L(5), L(6)) == -1, "ln 6 > ln 5")
        need(compare(L(6), lf_add(L(2), L(3))) == 0, "equal forms")
        need(compare(L(8), L(9)) == -1, "3 ln 2 < 2 ln 3")
        need(compare(L(1001), L(1000), 64) == 1, "ln 1001 > ln 1000")
        return "ln 6 > ln 5, ln 6 = ln 2 + ln 3, 3 ln 2 < 2 ln 3, ln 1001 > ln 1000 at 64 bits"

    def quantum():
        bell, a_marg = [1, 0, 0, 0], [F(1, 2), F(1, 2)]
        s_ab, s_a = shannon(bell), shannon(a_marg)
        need(s_ab == {} and s_a == ln2, "S(Phi+) = 0, S(A) = ln 2")
        need(lf_sub(lf_add(s_a, s_a), s_ab) == lf_scale(ln2, 2), "I(A:B) = 2 ln 2")
        need(lf_sub(s_ab, s_a) == lf_scale(ln2, -1), "S(A|B) = -ln 2")
        need(relative(bell, [F(1, 4)] * 4) == lf_scale(ln2, 2), "D(Phi+ || I/4) = 2 ln 2")
        d_plus = relative([1, 0], a_marg)  # |+><+| and I/2 in the +- basis
        need(d_plus == ln2 and compare(d_plus, {}) == 1, "D(+ || I/2) = ln 2 > 0 (Klein)")
        dep = [F(1) - F(1, 3) + F(1, 6), F(1, 6)]  # (2/3) |+><+| + (1/3) I/2 in the +- basis
        need(dep == [F(5, 6), F(1, 6)], "depolarised spectrum")
        d_after = relative(dep, a_marg)
        need(d_after == lf_sub(ln2, shannon(dep)) and compare(d_after, d_plus) == -1, "data processing, strict")
        need(sum(v * v / s for v, s in zip([1, 0], a_marg)) == 2, "Petz-Renyi-2 moment 2")
        t = spectrum_traces([F(1, 2), F(1, 3), F(1, 6)])
        need(t["traces"] == [1, F(7, 18), F(1, 6), F(49, 648)] and t["verdict"] == "MIXED", "power traces")
        need(spectrum_traces([1, 0])["verdict"] == "PURE", "pure")
        need(renyi([F(1, 2), F(1, 3), F(1, 6)], 2) == lf_scale(ln_rational(F(7, 18)), -1), "H_2 = -ln tr rho^2")
        return "S(Phi+)=0, I=2ln2, S(A|B)=-ln2, D(Phi+||I/4)=2ln2, D(+||I/2)=ln2 > D after dep_1/3; traces exact"

    def schur():
        g, n = grid(6, 3), 0
        for p in g:
            for r in g:
                if sorted(p) != sorted(r) and majorizes(p, r):
                    need(compare(shannon(p), shannon(r)) == -1, f"Schur {p} > {r}")
                    n += 1
                elif sorted(p) == sorted(r):
                    need(shannon(p) == shannon(r), "permutation invariance")
        need(n > 100, "more than 100 strictly ordered pairs")
        return f"(6,3) grid: {n} strict majorization pairs, entropy strictly smaller on the majorizing side"

    def renyi_order():
        n_eq = 0
        for p in grid(6, 3):
            hs = [renyi(p, a) for a in (0, 1, 2, 3)] + [min_entropy(p)]
            sup = [v for v in p if v > 0]
            uniform = len(set(sup)) == 1
            for x, y in zip(hs, hs[1:]):
                if uniform:
                    need(x == y, "equality on uniform support")
                else:
                    need(compare(x, y) == 1, f"strict Renyi order at {p}")
            n_eq += uniform
        return f"H_0 > H_1 > H_2 > H_3 > H_inf on 28 grid points, equal exactly on the {n_eq} uniform supports"

    def chain_and_correlation():
        n = nf = 0
        for shape in ((2, 2), (2, 3), (3, 2)):
            for w in tables(*shape):
                t = table(w)
                pa = [sum(r) for r in t]
                cond = {}
                for a, r in zip(pa, t):
                    if a > 0:
                        cond = lf_add(cond, lf_scale(shannon([v / a for v in r]), a))
                need(joint_entropy(w) == lf_add(shannon(pa), cond), "chain rule")
                need(conditional_entropy(w) == cond, "conditional entropy")
                tot, pb = sum(map(sum, w)), [sum(col) for col in zip(*w)]
                product = all(w[i][j] * tot == sum(w[i]) * pb[j] for i in range(len(w)) for j in range(len(w[0])))
                tc = total_correlation(w)
                if product:
                    need(tc == {}, "total correlation 0 on a product table")
                    nf += 1
                else:
                    need(tc != {} and compare(tc, {}) == 1, "total correlation > 0 off products")
                n += 1
        return f"{n} tables: chain rule exact, total correlation zero exactly on the {nf} product tables"

    def pinsker_and_processing():
        g, n = grid(4, 3), 0
        maps = ([[F(1, 2), F(1, 2), 0], [0, F(1, 2), F(1, 2)], [F(1, 2), 0, F(1, 2)]],
                [[1, 0, 0], [1, 0, 0], [0, 0, 1]])
        for p in g:
            for r in g:
                if min(r) == 0:
                    continue
                d = relative(p, r)
                tv = sum(abs(x - y) for x, y in zip(p, r)) / 2
                if p == r:
                    need(d == {}, "D(p||p) = 0")
                    continue
                need(compare_rational(d, 2 * tv * tv) == 1, f"Pinsker at {p}, {r}")
                for K in maps:
                    pk = [sum(p[i] * K[i][j] for i in range(3)) for j in range(3)]
                    rk = [sum(r[i] * K[i][j] for i in range(3)) for j in range(3)]
                    need(compare(relative(pk, rk), d) <= 0, "data processing")
                n += 1
        return f"Pinsker D > 2 TV^2 and data processing for 2 maps on {n} pairs of the (4,3) grid"

    def sturm_fixtures():
        gold = isolate([-1, -1, 1])
        verify_isolation([-1, -1, 1], gold)
        need(len(gold) == 2 and gold[1][0] == "interval", "x^2 - x - 1: two irrational roots")
        lo, hi = refine([-1, -1, 1], *gold[1][1], F(1, 2 ** 40))
        need((2 * lo - 1) ** 2 < 5 < (2 * hi - 1) ** 2, "golden ratio enclosed")
        r = isolate([0, -2, 0, 1])
        verify_isolation([0, -2, 0, 1], r)
        need([k for k, _, _ in r] == ["interval", "exact", "interval"] and r[1][1] == 0, "x^3 - 2x")
        need(all(a * a < 2 < b * b for a, b in (refine([0, -2, 0, 1], *r[2][1], F(1, 2 ** 30)),)), "sqrt 2")
        pl = isolate([-1, -1, 0, 1])
        verify_isolation([-1, -1, 0, 1], pl)
        need(len(pl) == 1, "x^3 - x - 1: one real root")
        lo, hi = refine([-1, -1, 0, 1], *pl[0][1], F(1, 10 ** 6))
        need(F(13247, 10000) < lo <= hi < F(13248, 10000), "plastic number in (1.3247, 1.3248)")
        dbl = pmul(pmul([F(-1, 2), 1], [F(-1, 2), 1]), [-2, 0, 1])
        d = isolate(dbl)
        verify_isolation(dbl, d)
        need([(k, m) for k, _, m in d] == [("interval", 1), ("exact", 2), ("interval", 1)], "Yun multiplicity 2")
        need(count_in([-2, 0, 1], 0, 2) == 1 and count_in([-2, 0, 1], -2, 2) == 2, "Sturm counts")
        need(count_in([-1, -1, 1], F(-1), F(1)) == 1, "count on (-1, 1]")
        return "golden ratio, 0 and +-sqrt2, plastic in (1.3247,1.3248), double root 1/2; certificates re-verified"

    def zeta5():
        psi = [-1, 1, 1]
        d5 = [-2, 5, 0, -5, 0, 1]
        need(pmul([-2, 1], pmul(psi, psi)) == ptrim(d5), "x^5 - 5x^3 + 5x - 2 = (x - 2) Psi_5^2")
        need(rational_roots(psi) == [], "Psi_5 has no rational root (irreducible of degree 2)")
        roots = isolate(psi)
        verify_isolation(psi, roots)
        ivs = [refine(psi, *loc, F(1, 2 ** 40)) for _, loc, _ in roots]
        p = _pi(60)
        a1 = cos_enc(p.midpoint * 2 / 5, 50)
        a2 = cos_enc(p.midpoint * 4 / 5, 50)
        width_pi = p.width
        for (lo, hi), (clo, chi), k in ((ivs[1], a1, 1), (ivs[0], a2, 2)):
            slack = 2 * k * width_pi
            need(lo - slack <= 2 * clo and 2 * chi <= hi + slack + F(1, 2 ** 38), f"2cos(2pi {k}/5) in its root interval")
        signs = []
        for lo, hi in (ivs[1], ivs[0]):
            v = ri.Interval(lo, hi) * 2 - 1
            w = ri.Interval(lo, hi) * 2 + 1
            need(v.lo > 0 or v.hi < 0, "sign of 2t - 1 decided")
            need(w.lo > 0 or w.hi < 0, "sign of 2t + 1 decided")
            signs.append(("+" if v.lo > 0 else "-", "+" if w.lo > 0 else "-"))
        need(signs == [("+", "+"), ("-", "-")], "signs (+,-) for 2t - 1 and for sqrt 5")
        need(pdivmod(pmul([1, 2], [1, 2]), psi)[1] == [F(5)], "(2t + 1)^2 = 5 mod Psi_5")
        return "Psi_5 | D_5 - 2; roots hold 2cos(2pi/5), 2cos(4pi/5); 2t-1 and sqrt5 = 2t+1 have signs (+,-)"

    def irrational_entropy():
        rho = [[F(2, 3), F(1, 6)], [F(1, 6), F(1, 3)]]
        need(charpoly(rho) == [F(7, 36), F(-1), F(1)], "charpoly x^2 - x + 7/36")
        wide = spectral_entropy(rho, 16)
        narrow = spectral_entropy(rho, 32)
        a, b = verify_spectral_entropy(wide)
        c, d = verify_spectral_entropy(narrow)
        need(not (b < c or d < a) and b - a <= F(1, 2 ** 16) and d - c <= F(1, 2 ** 32), "nested widths")
        need(c > 0 and d < F(7, 10), "0 < S < 7/10")
        need(all(k == "interval" for k, _, _ in narrow["roots"]), "irrational eigenvalues")
        s3 = [[x / 3 for x in r] + [0, 0] for r in rho] + [[0, 0, F(1, 3), 0], [0, 0, 0, F(1, 3)]]
        big = spectral_entropy(s3, 20)
        verify_spectral_entropy(big)
        need(sorted((k, m) for k, _, m in big["roots"]) == [("exact", 2), ("interval", 1), ("interval", 1)],
             "double eigenvalue 1/3")
        # eigenvalues lambda/3 and 1/3 twice: S = S(rho)/3 + ln 3
        h = enclosure(ln3, 40)
        need(big["entropy"][0] <= d / 3 + h[1] and c / 3 + h[0] <= big["entropy"][1], "S = S(rho)/3 + ln 3")
        return f"S(rho) in [{float_free(c)}, {float_free(d)}] (32 bits); 4x4 block with double eigenvalue 1/3 certified"

    def transcendental():
        out = []
        for bits in (16, 64, 100):
            for x in (F(1, 3), F(1), F(2), F(-7), F(50)):
                lo, hi = arctan(x, bits)
                need(hi - lo <= F(1, 2 ** bits), "arctan width")
            for x in (F(1, 3), F(5, 2), F(10), F(-100), F(1000)):
                for f in (sin_enc, cos_enc):
                    lo, hi = f(x, bits)
                    need(hi - lo <= F(1, 2 ** bits), "trig width")
            for x in (F(-1, 2), F(0), F(1, 3), F(9, 10)):
                lo, hi = arccos(x, bits)
                need(hi - lo <= F(1, 2 ** bits), "arccos width")
            for x in (F(3, 2), F(2), F(17, 8), F(100)):
                lo, hi = arccosh(x, bits)
                need(hi - lo <= F(1, 2 ** bits), "arccosh width")
        out.append("widths <= 2^-bits at 16, 64, 100 bits")
        a, b = arctan(1, 100)
        p = ri.pi_interval(40)
        need(4 * a <= PI_DIGITS + F(1, 10 ** 50) and PI_DIGITS - F(1, 10 ** 50) <= 4 * b, "4 arctan 1 holds pi")
        need(not (4 * b < p.lo or p.hi < 4 * a), "4 arctan 1 meets pi_interval")
        m1, m2 = arctan(F(1, 5), 100), arctan(F(1, 239), 100)
        need(not (16 * m1[1] - 4 * m2[0] < p.lo or p.hi < 16 * m1[0] - 4 * m2[1]), "Machin by Euler meets pi")
        for x in (F(1, 3), F(2), F(-7), F(50)):
            a, b = arctan(x, 60)
            s = ri.Interval(*_po.sin_interval(a, b, 40))
            c = ri.Interval(*cos_range(a, b))
            need((s / c).contains(x), f"tan(arctan {x})")
        for x in (F(-1, 2), F(0), F(1, 3), F(9, 10)):
            a, b = arccos(x, 60)
            need(ri.Interval(*cos_range(a, b)).contains(x), f"cos(arccos {x})")
        for x in (F(3, 2), F(2), F(17, 8), F(100)):
            a, b = arccosh(x, 60)
            # cosh increases on [0, oo): on [a, b] it lies in [(e^a + e^-b)/2, (e^b + e^-a)/2]
            clo = (ri.exp_point(a, 60)[0] + ri.exp_point(-b, 60)[0]) / 2
            chi = (ri.exp_point(b, 60)[1] + ri.exp_point(-a, 60)[1]) / 2
            need(0 <= a and clo <= x <= chi, f"cosh(arccosh {x})")
        for x in (F(1, 3), F(5, 2), F(10), F(-100), F(1000)):
            s, c = sin_enc(x, 60), cos_enc(x, 60)
            sq = ri.Interval(*s) ** 2 + ri.Interval(*c) ** 2
            need(sq.contains(1), f"sin^2 + cos^2 = 1 at {x}")
        vlo, vhi = _po.verifier_sin_bounds(F(50), F(50), 201)
        s = sin_enc(F(50), 64)
        need(not (s[1] < vlo or vhi < s[0]) and vhi - vlo < F(1, 10 ** 20), "sin 50 by two routes")
        p6 = ri.pi_interval(30)
        need(ri.Interval(*_po.sin_interval(p6.lo / 6, p6.hi / 6, 40)).contains(F(1, 2)), "sin(pi/6) = 1/2")
        need(ri.Interval(*cos_range(p6.lo / 3, p6.hi / 3)).contains(F(1, 2)), "cos(pi/3) = 1/2")
        a, b = arccos(F(-1, 2), 60)
        need(not (b < 2 * p6.lo / 3 or 2 * p6.hi / 3 < a), "arccos(-1/2) = 2pi/3")
        out.append("4 arctan 1 = pi, tan(arctan), cos(arccos), cosh(arccosh), sin^2+cos^2, sin 50 by Lagrange")
        return "; ".join(out)

    def neville_gap():
        nodes, boxes, x = [F(0), F(2), F(1)], [(F(-1), F(1))] * 3, F(3)
        rec = neville_interval(nodes, boxes, x)
        need(rec == ri.Interval(-13, 13), "recursive Neville [-13, 13]")
        ws = lagrange_weights(nodes, x)
        need(ws == [1, 3, -3] and sum(abs(w) for w in ws) == 7, "Lagrange weights 1, 3, -3")
        tight = lagrange_replay(nodes, boxes, x, 6)
        need(tight == (-7, 7), "tight enclosure [-7, 7]")
        for corner in itertools.product((F(-1), F(1)), repeat=3):
            v = sum(w * c for w, c in zip(ws, corner))
            need(rec.contains(v) and -7 <= v <= 7, "corner inside both")
        need(rec.contains(10), "10 hides in the recursive box")
        return "recursive [-13, 13] (width 26) vs tight [-7, 7] (width 14); 8 corners in both; 10 only in the recursive box"

    def node_vanishing():
        lengths = (4, 6, 8)
        ws = [_nev.neville_at_zero(lengths, [F(int(i == j)) for j in range(3)], 2).value for i in range(3)]
        need(ws == [F(4, 15), F(-81, 35), F(64, 21)], "weights")
        nodes = [F(1, l * l) for l in lengths]
        need([sum(w * x ** k for w, x in zip(ws, nodes)) for k in range(3)] == [1, 0, 0], "moments 1, 0, 0")
        need(sum(abs(w) for w in ws) == F(197, 35), "sum |w| = 197/35")
        H = lambda x: (x - nodes[0]) * (x - nodes[1]) * (x - nodes[2])  # noqa: E731
        need(all(H(x) == 0 for x in nodes) and H(F(0)) == F(-1, 36864), "H vanishes at nodes, H(0) = -1/36864")
        f, c1, c2 = F(3, 2), F(4), F(-7)
        base = [f + c1 * x + c2 * x * x for x in nodes]
        for s in (F(1), F(36864), F(-10 ** 6)):
            moved = [f + c1 * x + c2 * x * x + s * H(x) for x in nodes]
            need(moved == base, "equal samples")
            e1 = _nev.neville_at_zero(lengths, base, 2)
            e2 = _nev.neville_at_zero(lengths, moved, 2)
            need(e1.value == e2.value == f and e1.status == _nev.STATUS, "same extrapolant, labelled proxy")
            need(f + s * H(F(0)) != f, "values at 0 differ")
        z = _nev.neville_at_zero(lengths, [912, 33012, 973824], 2)
        need(z.value == sum(w * v for w, v in zip(ws, (912, 33012, 973824))), "apex = sum w_i Z_i")
        need(z.value == F(20241820, 7) and z.value != F(99562368, 35), "20241820/7, not 99562368/35")
        need(z.status == "UNCERTIFIED_EXTRACTION_PROXY", "proxy label")
        return ("weights 4/15, -81/35, 64/21; H(0) = -1/36864 moves g(0) with equal samples; "
                "(912, 33012, 973824) extrapolate to 20241820/7 (a proxy), not the 99562368/35 of the source comment")

    return [("fixture:log_forms_exact", forms_exact),
            ("fixture:independence_integer_route", independence_route),
            ("fixture:ln_reference_digits_and_two_routes", ln_digits),
            ("fixture:compare_orders_forms", ordering),
            ("fixture:quantum_supplied_spectra", quantum),
            ("census:schur_concavity_6_3", schur),
            ("census:renyi_order_6_3", renyi_order),
            ("census:chain_rule_total_correlation", chain_and_correlation),
            ("census:pinsker_data_processing_4_3", pinsker_and_processing),
            ("fixture:sturm_isolation", sturm_fixtures),
            ("fixture:zeta5_golden_witness", zeta5),
            ("fixture:irrational_spectrum_entropy", irrational_entropy),
            ("fixture:transcendental_enclosures", transcendental),
            ("countermodel:neville_interval_dependency", neville_gap),
            ("countermodel:neville_node_vanishing", node_vanishing)]


def cos_range(lo, hi):
    """cos over [lo, hi]: cos at lo by `cos_enc` widened by hi - lo (|cos'| <= 1)."""
    a, b = cos_enc(lo, 80)
    w = hi - lo
    return a - w, b + w


def float_free(x, digits=6):
    sign = "-" if x < 0 else ""
    x = abs(x)
    whole = x.numerator // x.denominator
    frac = (x - whole) * 10 ** digits
    return f"{sign}{whole}.{frac.numerator // frac.denominator:0{digits}d}"


def _refusal_cases():
    rho = [[F(2, 3), F(1, 6)], [F(1, 6), F(1, 3)]]
    cert = spectral_entropy(rho, 16)
    gold = isolate([-1, -1, 1])

    def forged_entropy():
        lo, hi = cert["entropy"]
        verify_spectral_entropy(dict(cert, entropy=(lo + F(1, 2 ** 12), hi)))

    def forged_charpoly():
        cp = list(cert["charpoly"])
        cp[0] += F(1, 100)
        verify_spectral_entropy(dict(cert, charpoly=cp))

    def forged_root_interval():
        roots = list(cert["roots"])
        k, (lo, hi), m = roots[0]
        roots[0] = (k, (hi, hi + F(1, 64)), m)
        verify_spectral_entropy(dict(cert, roots=roots))

    def dropped_root():
        verify_isolation([-1, -1, 1], gold[:1])

    def fake_exact_root():
        verify_isolation([-1, -1, 1], [("exact", F(1), 1), gold[1]])

    def wrong_multiplicity():
        dbl = pmul(pmul([F(-1, 2), 1], [F(-1, 2), 1]), [-2, 0, 1])
        verify_isolation(dbl, [(k, loc, 1) for k, loc, _ in isolate(dbl)])

    def overlapping():
        (k, (lo, hi), m) = gold[1]
        verify_isolation([-1, -1, 1], [gold[0], (k, (lo, hi), m), (k, (lo, hi), m)])

    def undecided_sign():
        compare(ln_rational(1001), ln_rational(1000), 4)

    def support_refused():
        relative([F(1, 2), F(1, 2)], [1, 0])

    def float_mass():
        shannon([0.5, F(1, 2)])

    def bad_distribution():
        shannon([F(1, 2), F(1, 3)])

    def zero_log():
        ln_rational(0)

    def factor_budget():
        ln_rational(1000003 * 1000033, budget=10)

    def forged_zero_form():
        form_value_is_zero({6: F(1), 2: F(-1), 3: F(-1)})

    def arccos_domain():
        arccos(F(2), 16)

    def arccosh_domain():
        arccosh(F(1, 2), 16)

    def trig_too_large():
        sin_enc(F(2 ** 40), 16)

    def precision_too_high():
        enclosure(ln_rational(2), MAX_BITS + 1)

    def replay_hidden_target():
        lagrange_replay([F(0), F(2), F(1)], [(F(-1), F(1))] * 3, F(3), 10)

    def reversed_interval():
        count_in([-2, 0, 1], 2, 0)

    def zero_polynomial():
        isolate([0, 0])

    blk = [[x / 2 for x in r] + [0, 0] for r in rho] + [[0, 0] + [x / 2 for x in r] for r in rho]
    bc = spectral_entropy(blk, 12)

    def forged_interval_multiplicity():
        r = bc["roots"]
        forged = [(r[0][0], r[0][1], 3), (r[1][0], r[1][1], 1)]
        tot = ri.Interval(0)
        for _, (lo, hi), m in forged:
            ln = ri.ln_interval(ri.Interval(lo, hi), 60)
            tot = tot + ri.Interval(lo, hi) * ri.Interval(-ln.hi, -ln.lo) * m
        verify_spectral_entropy(dict(bc, roots=forged, entropy=(tot.lo, tot.hi)))

    def isolation_multiplicity_seven():
        verify_isolation([-1, -1, 1], [(k, loc, 7) for k, loc, _ in gold])

    def interval_from_zero():
        r = [("interval", (F(0), F(1, 2)), 1), ("interval", (F(51, 100), F(1)), 1)]
        verify_spectral_entropy(dict(cert, roots=r, entropy=(F(-10), F(10))))

    def trace_not_one():
        spectral_entropy([[F(1, 2), 0], [0, F(1, 3)]], 16)

    def not_symmetric():
        verify_spectral_entropy(dict(cert, matrix=[[F(1, 2), 1], [0, F(1, 2)]]))

    def not_psd():
        spectral_entropy([[F(3, 2), 0], [0, F(-1, 2)]], 16)

    def neville_extraction_forged():
        z = _nev.neville_at_zero((4, 6, 8), [912, 33012, 973824], 2)
        try:
            _nev.Extraction(F(2845), z.status, z.assumptions, z.provenance)
        except ValueError as exc:
            raise Refusal(f"DER-181 refuses a forged extraction value: {exc}") from None

    return [("refusal:forged_entropy_enclosure", forged_entropy),
            ("refusal:forged_charpoly", forged_charpoly),
            ("refusal:root_interval_without_sign_change", forged_root_interval),
            ("refusal:certificate_drops_a_root", dropped_root),
            ("refusal:fake_exact_root", fake_exact_root),
            ("refusal:wrong_multiplicity", wrong_multiplicity),
            ("refusal:overlapping_root_intervals", overlapping),
            ("refusal:sign_undecided_at_4_bits", undecided_sign),
            ("refusal:relative_entropy_support", support_refused),
            ("refusal:float_mass", float_mass),
            ("refusal:masses_not_summing_to_one", bad_distribution),
            ("refusal:log_of_zero", zero_log),
            ("refusal:factorisation_budget", factor_budget),
            ("refusal:non_prime_form_key", forged_zero_form),
            ("refusal:arccos_out_of_domain", arccos_domain),
            ("refusal:arccosh_out_of_domain", arccosh_domain),
            ("refusal:trig_argument_too_large", trig_too_large),
            ("refusal:precision_above_limit", precision_too_high),
            ("refusal:lagrange_replay_hidden_target", replay_hidden_target),
            ("refusal:reversed_sturm_interval", reversed_interval),
            ("refusal:zero_polynomial_isolation", zero_polynomial),
            ("refusal:forged_neville_extraction", neville_extraction_forged),
            ("refusal:forged_interval_multiplicity_3_1", forged_interval_multiplicity),
            ("refusal:isolation_interval_multiplicity_7", isolation_multiplicity_seven),
            ("refusal:interval_eigenvalue_from_zero", interval_from_zero),
            ("refusal:density_trace_not_one", trace_not_one),
            ("refusal:density_not_symmetric", not_symmetric),
            ("refusal:density_not_psd", not_psd)]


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
        print(json.dumps({"label": LABEL, "ok": good, "cases": res}, indent=1))
    else:
        for r in res:
            print(f"{'ok  ' if r['ok'] else 'FAIL'} {r['case']}: {r['detail']}")
        na = sum(r["expect"] == "accept" for r in res)
        nr = sum(r["expect"] == "refuse" for r in res)
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({na} valid accepted, {nr} adversarial refused) {LABEL}: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
