#!/usr/bin/env python3
"""Exact check of rational frame functions that are not quadratic (rational Gleason
countermodels). Every figure is FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; no legacy data file
is loaded and nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795,
  code/python/tests/test_fq_gleason_qi3_frame_functions.py sections 4 to 9A: the
  lead-coordinate residual `s3` on Q(i)^3, `exotic_qi3 = (1 + s3) / 3`, the Hermitian
  cross product, nine-ray tomography, the seven-ray kernel relation, the archimedean
  sequences and the negative controls (unsigned `s3`, split prime 5).
- TFQM 127b151...: code/python/src/qm/born_effect_valuation.py (the parity function on the
  rational sphere and its six-ray linear system) and code/python/src/qm/frame_function.py
  (the Cabello bases, the Peres rays and the positivity-gap form `rho2`, rebuilt below as
  literals).

What is checked, all with int and fractions.Fraction:
1. Real `s3` (as in `WitnessedDifference.RationalGleasonCountermodels.s3`: the class of the
   unit part of N(v) modulo 3 when v_3(N(v)) is odd, else 0) equals the TFQM
   lead-coordinate `s3` on every real vector of a box: on real vectors the
   leading-coordinate factor is a square and drops out.
2. On every orthogonal frame of a real box (w a multiple of u x v): `s3` sums to 0, the
   2-adic sign `sgn` sums to 0 (so `exotic3 = 1 + sgn` sums to 3), parity sums to 1 on
   sphere rays, N(u)N(v)N(w) = det^2, and the pair identity holds.
3. On every orthogonal pair of a Gaussian box (w = Hermitian cross product): the TFQM `s3`
   sums to 0, `exotic_qi3` sums to 1, |det|^2 = N(u)N(v)N(w). This is the Q(i)^3 statement
   that the Lean module does not carry; it is checked here on a bounded set only.
4. Nine-ray tomography reconstructs Hermitian forms; `s3` reconstructs to 0 and
   `exotic_qi3` to I/3, yet both differ from their reconstruction at (1, 1, 1); the
   seven-ray kernel relation vanishes on quadratic forms and is 1 on `s3`.
5. The six-ray system for parity is inconsistent (rank test with `solve_exact` /
   `rank_exact` reused from scripts/check_cycle_balance_phi1.py); the five-ray subsystem is
   consistent.
6. `s3(9m + 1, 1, 1) = 1` and `s3(9m + 7, 1, 1) = -1` for m < 60 (no continuity at e_1).
7. `4 rho2` is nonnegative on the 18 Cabello and 24 Peres rays, its norm-weighted sum is
   16 on every Cabello context and on every Peres basis (exactly 24 of the C(24, 4)
   four-subsets are bases), and it is -2 at (2, 1, 0, 0).
8. Dimension two: the binary and axis functions sum to 1 (resp. 2) on every orthogonal
   pair of a box and are not quadratic on four rays.
Negative controls (must break): unsigned `abs(s3)` sums to 2 on a frame; the 5-adic
analogue of s3 (5 splits in Z[i]) sums to 1 on the frame (2+i)e1, e2, e3; `pairSign` read
modulo 2 instead of 4 sums to -2 on the frame (1,1,0), (1,-1,0), (0,0,1) inside the IsRay
carrier; a parity read on non-sphere rays breaks additivity.
Refusals: non-orthogonal or zero frames, zero rays in a context, non-integer (float, bool,
Fraction) coordinates, wrong-length vectors, forged tables, and a context table that is not
the Lean CabelloParity table (read from lean4/WitnessedDifference/CabelloParity.lean).

Not checked: real-valued or continuous statements, the s7/s11 variants, sections 9B on.

Usage: python3 scripts/check_rational_gleason.py [--json]
Exit status 0 exactly when every valid control is accepted, every negative control
breaks, and every adversarial control is refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import re
import sys
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CYCLE_BALANCE = ROOT / "scripts/check_cycle_balance_phi1.py"


def _load_linear_algebra():
    spec = importlib.util.spec_from_file_location("_rg_cycle_balance", CYCLE_BALANCE)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


_CB = _load_linear_algebra()
solve_exact = _CB.solve_exact
rank_exact = _CB.rank_exact


class Refusal(Exception):
    """An input or a certificate was rejected."""


# ---------------------------------------------------------------- input checks
def _is_int(x):
    return isinstance(x, int) and not isinstance(x, bool)


def check_vec(v, n, name="vector"):
    if not isinstance(v, (tuple, list)) or len(v) != n:
        raise Refusal(f"{name} must have length {n}: {v!r}")
    for x in v:
        if not _is_int(x):
            raise Refusal(f"{name} has a non-integer coordinate {x!r}")
    return tuple(v)


def check_gvec(v, name="Gaussian vector"):
    """A vector of Z[i]^3 as three (re, im) integer pairs."""
    if not isinstance(v, (tuple, list)) or len(v) != 3:
        raise Refusal(f"{name} must have three coordinates: {v!r}")
    return tuple(check_vec(z, 2, name) for z in v)


# ---------------------------------------------------------------- real vectors
def dot3(u, v):
    return u[0] * v[0] + u[1] * v[1] + u[2] * v[2]


def norm3(v):
    return dot3(v, v)


def cross3(u, v):
    return (u[1] * v[2] - u[2] * v[1], u[2] * v[0] - u[0] * v[2], u[0] * v[1] - u[1] * v[0])


def check_real_frame(u, v, w):
    u, v, w = (check_vec(x, 3) for x in (u, v, w))
    if any(x == (0, 0, 0) for x in (u, v, w)):
        raise Refusal("a frame vector is zero")
    if dot3(u, v) or dot3(u, w) or dot3(v, w):
        raise Refusal(f"not pairwise orthogonal: {u}, {v}, {w}")
    return u, v, w


def v_p(n, p):
    """p-adic valuation of a nonzero integer."""
    if not _is_int(n) or n == 0:
        raise Refusal(f"valuation of {n!r}")
    n, k = abs(n), 0
    while n % p == 0:
        n //= p
        k += 1
    return k, n


def s3_real(v):
    """The Lean `s3` on Z^3: 0 for even v_3(N), else +1 or -1 as the unit part of N is 1
    or 2 modulo 3."""
    v = check_vec(v, 3)
    if v == (0, 0, 0):
        raise Refusal("s3 of the zero vector")
    k, a = v_p(norm3(v), 3)
    if k % 2 == 0:
        return 0
    return 1 if a % 3 == 1 else -1


def pair_sign(x, y, modulus=4):
    return -1 if (x - y) % modulus == 0 else 1


def sgn(v, modulus=4):
    """The 2-adic sign on a vector with not all coordinates even."""
    a, b, c = check_vec(v, 3)
    pat = (a % 2, b % 2, c % 2)
    if pat == (0, 0, 0):
        raise Refusal(f"sgn needs a coordinate that is odd: {v}")
    if pat == (1, 1, 0):
        return pair_sign(a, b, modulus)
    if pat == (1, 0, 1):
        return pair_sign(a, c, modulus)
    if pat == (0, 1, 1):
        return pair_sign(b, c, modulus)
    return 0


def odd_rep(v):
    """Divide by the largest power of 2 dividing every coordinate."""
    v = check_vec(v, 3)
    if v == (0, 0, 0):
        raise Refusal("ray of the zero vector")
    while all(x % 2 == 0 for x in v):
        v = tuple(x // 2 for x in v)
    return v


def exotic3(v):
    """Three times the exotic frame function: 1 + sgn, values 0, 1, 2."""
    return 1 + sgn(odd_rep(v))


def is_sphere_ray(v):
    v = check_vec(v, 3)
    if v == (0, 0, 0) or all(x % 2 == 0 for x in v):
        return False
    n = norm3(v)
    r = _isqrt(n)
    return r * r == n


def _isqrt(n):
    if n < 0:
        raise Refusal("negative square root")
    x = 0
    while (x + 1) * (x + 1) <= n:
        x += 1
    return x


def parity(v):
    return 1 if check_vec(v, 3)[2] % 2 == 1 else 0


def real_box(r):
    return [v for v in product(range(-r, r + 1), repeat=3) if v != (0, 0, 0)]


def real_frames(r):
    """Orthogonal frames (u, v, w) with u, v in the box, u < v, w = (u x v) / gcd."""
    vs = real_box(r)
    out = []
    for i, u in enumerate(vs):
        for v in vs[i + 1:]:
            if dot3(u, v) == 0:
                w = cross3(u, v)
                g = _gcd3(w)
                out.append((u, v, tuple(x // g for x in w)))
    return out


def _gcd3(v):
    from math import gcd
    return gcd(gcd(abs(v[0]), abs(v[1])), abs(v[2]))


# ---------------------------------------------------------------- Gaussian vectors
def gmul(z, w):
    return (z[0] * w[0] - z[1] * w[1], z[0] * w[1] + z[1] * w[0])


def gconj(z):
    return (z[0], -z[1])


def gnorm(z):
    return z[0] * z[0] + z[1] * z[1]


def gsub(z, w):
    return (z[0] - w[0], z[1] - w[1])


def gadd(z, w):
    return (z[0] + w[0], z[1] + w[1])


def gdot(u, v):
    """<u, v> = sum conj(u_j) v_j."""
    acc = (0, 0)
    for a, b in zip(u, v):
        acc = gadd(acc, gmul(gconj(a), b))
    return acc


def gnorm3(u):
    return sum(gnorm(z) for z in u)


def herm_cross(u, v):
    return (gconj(gsub(gmul(u[1], v[2]), gmul(u[2], v[1]))),
            gconj(gsub(gmul(u[2], v[0]), gmul(u[0], v[2]))),
            gconj(gsub(gmul(u[0], v[1]), gmul(u[1], v[0]))))


def gdet(u, v, w):
    t1 = gmul(u[0], gsub(gmul(v[1], w[2]), gmul(v[2], w[1])))
    t2 = gmul(u[1], gsub(gmul(v[0], w[2]), gmul(v[2], w[0])))
    t3 = gmul(u[2], gsub(gmul(v[0], w[1]), gmul(v[1], w[0])))
    return gadd(gsub(t1, t2), t3)


def _v3_frac(q):
    return v_p(q.numerator, 3)[0] - v_p(q.denominator, 3)[0]


def _u3_frac(q):
    rem = (v_p(q.numerator, 3)[1] * v_p(q.denominator, 3)[1]) % 3
    return 1 if rem == 1 else -1


def s3_lead(u):
    """The TFQM lead-coordinate residual on Q(i)^3 (integer representatives)."""
    u = check_gvec(u)
    vn = Fraction(gnorm3(u))
    if vn == 0:
        raise Refusal("s3 of the zero vector")
    if _v3_frac(vn) % 2 == 0:
        return Fraction(0)
    for z in u[:2]:
        c = Fraction(gnorm(z))
        if c > 0 and _v3_frac(c) < _v3_frac(vn):
            return Fraction(_u3_frac(c) * _u3_frac(vn))
    return Fraction(_u3_frac(Fraction(gnorm(u[2]))) * _u3_frac(vn))


def exotic_qi3(u):
    return (1 + s3_lead(u)) / 3


def real_as_gauss(v):
    return tuple((x, 0) for x in check_vec(v, 3))


def gauss_rays(r):
    """Nonzero vectors of the box {-r..r}^6, one per class under multiplication by i."""
    seen, out = set(), []
    for t in product(range(-r, r + 1), repeat=6):
        u = ((t[0], t[1]), (t[2], t[3]), (t[4], t[5]))
        if u == ((0, 0), (0, 0), (0, 0)) or u in seen:
            continue
        cls = [u]
        for _ in range(3):
            cls.append(tuple(gmul((0, 1), z) for z in cls[-1]))
        seen.update(cls)
        out.append(u)
    return out


def check_gauss_frame(u, v, w):
    u, v, w = (check_gvec(x) for x in (u, v, w))
    zero = ((0, 0), (0, 0), (0, 0))
    if zero in (u, v, w):
        raise Refusal("a frame vector is zero")
    if gdot(u, v) != (0, 0) or gdot(u, w) != (0, 0) or gdot(v, w) != (0, 0):
        raise Refusal("not pairwise orthogonal")
    return u, v, w


# ---------------------------------------------------------------- Hermitian tomography
E = [((1, 0), (0, 0), (0, 0)), ((0, 0), (1, 0), (0, 0)), ((0, 0), (0, 0), (1, 0))]


def _ray_sum(j, k, z):
    v = [(0, 0), (0, 0), (0, 0)]
    v[j] = (1, 0)
    v[k] = z
    return tuple(v)


PAIRS = [(0, 1), (0, 2), (1, 2)]
NINE_RAYS = E + [_ray_sum(j, k, (1, 0)) for j, k in PAIRS] + \
    [_ray_sum(j, k, (0, 1)) for j, k in PAIRS]


def herm_eval(h, v):
    """<v, H v> for H given by diagonal d and off-diagonal (a_jk + i b_jk), as an int or
    Fraction: sum d_j |v_j|^2 + 2 sum Re(conj(v_j) (a + i b) v_k)."""
    d, off = h
    total = sum(Fraction(d[j]) * gnorm(v[j]) for j in range(3))
    for (j, k), (a, b) in zip(PAIRS, off):
        p = gmul(gconj(v[j]), v[k])  # conj(v_j) v_k
        total += 2 * (Fraction(a) * p[0] - Fraction(b) * p[1])
    return total


def tomography(f):
    """Reconstruct (d, off) from the values of a ray function on the nine rays, with
    the ray function read on unnormalised vectors as f(v) * N(v)."""
    vals = [Fraction(f(v)) * gnorm3(v) for v in NINE_RAYS]
    d = vals[:3]
    off = []
    for idx, (j, k) in enumerate(PAIRS):
        a = (vals[3 + idx] - d[j] - d[k]) / 2
        b = -(vals[6 + idx] - d[j] - d[k]) / 2
        off.append((a, b))
    return (tuple(d), tuple(off))


def kernel_value(f):
    """Q(1,1,1) + sum Q(e_j) - sum Q(e_j + e_k), read on unnormalised vectors."""
    q = lambda v: Fraction(f(v)) * gnorm3(v)
    one = ((1, 0), (1, 0), (1, 0))
    return q(one) + sum(q(e) for e in E) - sum(q(_ray_sum(j, k, (1, 0))) for j, k in PAIRS)


# ---------------------------------------------------------------- four-dimensional tables
CABELLO_BASES = (
    ((0, 0, 0, 1), (0, 0, 1, 0), (1, 1, 0, 0), (1, -1, 0, 0)),
    ((0, 0, 0, 1), (0, 1, 0, 0), (1, 0, 1, 0), (1, 0, -1, 0)),
    ((1, -1, 1, -1), (1, -1, -1, 1), (1, 1, 0, 0), (0, 0, 1, 1)),
    ((1, -1, 1, -1), (1, 1, 1, 1), (1, 0, -1, 0), (0, 1, 0, -1)),
    ((0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 1), (1, 0, 0, -1)),
    ((1, -1, -1, 1), (1, 1, 1, 1), (1, 0, 0, -1), (0, 1, -1, 0)),
    ((1, 1, -1, 1), (1, 1, 1, -1), (1, -1, 0, 0), (0, 0, 1, 1)),
    ((1, 1, -1, 1), (-1, 1, 1, 1), (1, 0, 1, 0), (0, 1, 0, -1)),
    ((1, 1, 1, -1), (-1, 1, 1, 1), (1, 0, 0, 1), (0, 1, -1, 0)),
)

# 4 rho2 with trace 4 (rho2 has entries 0, -1/4, 1/2, 1/4).
RHO2_TIMES_4 = ((0, -1, 0, 0), (-1, 2, 0, 1), (0, 0, 2, 0), (0, 1, 0, 0))


def dot4(u, v):
    return sum(a * b for a, b in zip(u, v))


def form4(m, v):
    v = check_vec(v, 4)
    return sum(v[i] * m[i][j] * v[j] for i in range(4) for j in range(4))


def peres_rays():
    out = []
    for v in product((-1, 0, 1), repeat=4):
        nz = [x for x in v if x]
        if len(nz) in (1, 2, 4) and nz[0] == 1:
            out.append(v)
    return out


def check_bases(bases):
    for b in bases:
        if len(b) != 4:
            raise Refusal(f"a context must have four rays: {b}")
        for u in b:
            check_vec(u, 4, "ray")
            if all(x == 0 for x in u):
                raise Refusal(f"a context contains the zero vector: {b}")
        for u, w in combinations(b, 2):
            if dot4(u, w):
                raise Refusal(f"rays {u}, {w} of a context are not orthogonal")


CABELLO_LEAN = ROOT / "lean4/WitnessedDifference/CabelloParity.lean"
_VEC4 = re.compile(r"⟨\s*(-?\d+),\s*(-?\d+),\s*(-?\d+),\s*(-?\d+)\s*⟩")


def _lean_list(text, name):
    m = re.search(rf"def {name} : List Vec4 :=\s*\[(.*?)\]", text, re.S)
    if m is None:
        raise Refusal(f"{name} not found in CabelloParity.lean")
    return [tuple(int(x) for x in v) for v in _VEC4.findall(m.group(1))]


def lean_cabello_table(path=CABELLO_LEAN):
    """The rays, contexts and H020 rays of WitnessedDifference.CabelloParity, read from the
    Lean source; rays are moved to the source coordinates by recoord (x, y, z, w) -> (w, y, x, z)."""
    text = Path(path).read_text(encoding="utf-8")
    rays = _lean_list(text, "rayList")
    h020 = _lean_list(text, "h020RayList")
    ctx = re.findall(r"\|\s*\d+\s*=>\s*⟨(\d+),\s*(\d+),\s*(\d+),\s*(\d+)⟩",
                     text.split("def context : Fin 9 → Tetrad", 1)[1].split("\n\n", 1)[0])
    if len(rays) != 18 or len(h020) != 18 or len(ctx) != 9:
        raise Refusal("unexpected CabelloParity table sizes")
    recoord = lambda u: (u[3], u[1], u[0], u[2])
    contexts = [tuple(recoord(rays[int(i)]) for i in c) for c in ctx]
    return contexts, h020


def _up_to_sign(v):
    first = next(x for x in v if x != 0)
    return tuple(v) if first > 0 else tuple(-x for x in v)


def match_lean_cabello(bases, path=CABELLO_LEAN):
    """Refuse unless `bases` is the Lean Cabello table: the same nine contexts (as sets of
    rays up to sign, after recoord), the H020 ray set, and every ray in exactly two contexts."""
    check_bases(bases)
    contexts, h020 = lean_cabello_table(path)
    mine = sorted(sorted(_up_to_sign(v) for v in b) for b in bases)
    lean = sorted(sorted(_up_to_sign(v) for v in b) for b in contexts)
    if mine != lean:
        raise Refusal("contexts differ from the Lean CabelloParity table")
    rays = {_up_to_sign(v) for b in bases for v in b}
    if rays != {_up_to_sign(v) for v in h020}:
        raise Refusal("rays differ from the Lean H020 table")
    for r in rays:
        if sum(r in {_up_to_sign(v) for v in b} for b in bases) != 2:
            raise Refusal(f"ray {r} is not in exactly two contexts")
    return len(rays)


def weighted_context_sum(m, basis):
    """sum over the basis of 4 * <v, M v> / N(v): with M = 4 rho2 this is 4 tr(M) = 16."""
    return sum(Fraction(4 * form4(m, v), dot4(v, v)) for v in basis)


def positivity_gap(m, bases):
    check_bases(bases)
    if sum(m[i][i] for i in range(4)) != 4:
        raise Refusal("4 rho2 must have trace 4")
    rays = {v for b in bases for v in b}
    neg = [v for v in rays if form4(m, v) < 0]
    if neg:
        raise Refusal(f"form negative on a declared ray {neg[0]}")
    sums = {weighted_context_sum(m, b) for b in bases}
    if sums != {Fraction(16)}:
        raise Refusal(f"context sums {sorted(sums)} are not all 16")
    return {"rays": len(rays), "contexts": len(bases), "witness": form4(m, (2, 1, 0, 0))}


# ---------------------------------------------------------------- dimension two
def binary(v):
    x, y = check_vec(v, 2)
    if (x, y) == (0, 0):
        raise Refusal("binary of the zero vector")
    if y == 0:
        return 1
    return 1 if x * y > 0 else 0


def axis2(u):
    (xr, xi), (yr, yi) = check_vec(u[0], 2), check_vec(u[1], 2)
    if (xr, xi, yr, yi) == (0, 0, 0, 0):
        raise Refusal("axis function of the zero vector")
    if (yr, yi) == (0, 0):
        return 2
    if (xr, xi) == (0, 0):
        return 0
    return 1


# ---------------------------------------------------------------- the cases
def _real_frame_case():
    frames = real_frames(3)
    sphere = 0
    for u, v, w in frames:
        check_real_frame(u, v, w)
        if s3_real(u) + s3_real(v) + s3_real(w) != 0:
            raise AssertionError(f"s3 frame sum at {u, v, w}")
        if sgn(odd_rep(u)) + sgn(odd_rep(v)) + sgn(odd_rep(w)) != 0:
            raise AssertionError(f"sgn frame sum at {u, v, w}")
        if exotic3(u) + exotic3(v) + exotic3(w) != 3:
            raise AssertionError("exotic frame sum")
        d = dot3(cross3(u, v), w)
        if norm3(u) * norm3(v) * norm3(w) != d * d:
            raise AssertionError("frame norm product")
        c = cross3(u, v)[0]
        if norm3(u) * norm3(v) != c * c + v[0] * v[0] * norm3(u) + u[0] * u[0] * norm3(v):
            raise AssertionError("pair identity")
        if all(is_sphere_ray(x) for x in (u, v, w)):
            sphere += 1
            if parity(u) + parity(v) + parity(w) != 1:
                raise AssertionError("parity frame sum")
    if sphere == 0:
        raise AssertionError("no sphere frame in the box")
    return f"{len(frames)} real frames (box 3): s3, sgn, exotic, det^2, pair identity; {sphere} sphere frames"


def _real_lead_case():
    vs = real_box(4)
    for v in vs:
        if Fraction(s3_real(v)) != s3_lead(real_as_gauss(v)):
            raise AssertionError(f"real s3 differs from lead-coordinate s3 at {v}")
    return f"real s3 equals the lead-coordinate s3 on {len(vs)} vectors of the box 4"


def _gauss_frame_case():
    rays = gauss_rays(1)
    count = 0
    for i, u in enumerate(rays):
        for v in rays[i + 1:]:
            if gdot(u, v) != (0, 0):
                continue
            w = herm_cross(u, v)
            check_gauss_frame(u, v, w)
            count += 1
            if s3_lead(u) + s3_lead(v) + s3_lead(w) != 0:
                raise AssertionError(f"Gaussian s3 frame sum at {u, v}")
            if exotic_qi3(u) + exotic_qi3(v) + exotic_qi3(w) != 1:
                raise AssertionError("exotic_qi3 frame sum")
            if gnorm(gdet(u, v, w)) != gnorm3(u) * gnorm3(v) * gnorm3(w):
                raise AssertionError("Gaussian det identity")
    if count < 100:
        raise AssertionError("too few Gaussian frames")
    nonzero = sum(1 for u in rays if s3_lead(u) != 0)
    return f"{count} Gaussian frames over {len(rays)} rays: s3 sums 0, exotic_qi3 sums 1; s3 != 0 on {nonzero} rays"


def _tomography_case():
    samples = [((Fraction(2, 7), Fraction(3, 7), Fraction(2, 7)),
                ((Fraction(1, 5), Fraction(-3, 8)), (Fraction(-2, 9), Fraction(5, 13)),
                 (Fraction(4, 11), Fraction(-1, 6)))),
               ((1, 0, -2), ((0, 1), (3, 0), (-1, -1)))]
    probes = gauss_rays(1)[:60]
    for h in samples:
        h = (tuple(Fraction(x) for x in h[0]), tuple((Fraction(a), Fraction(b)) for a, b in h[1]))
        rec = tomography(lambda v: herm_eval(h, v) / gnorm3(v))
        if rec != h:
            raise AssertionError("tomography does not reconstruct")
        for v in probes:
            if herm_eval(rec, v) != herm_eval(h, v):
                raise AssertionError("reconstructed form differs")
        if kernel_value(lambda v: herm_eval(h, v) / gnorm3(v)) != 0:
            raise AssertionError("kernel relation fails on a quadratic form")
    zero = ((0, 0, 0), ((0, 0), (0, 0), (0, 0)))
    if tomography(s3_lead) != tuple((tuple(Fraction(x) for x in zero[0]),
                                     tuple((Fraction(a), Fraction(b)) for a, b in zero[1]))):
        raise AssertionError("s3 does not reconstruct to 0")
    third = tomography(exotic_qi3)
    if third[0] != (Fraction(1, 3),) * 3 or any(p != (0, 0) for p in third[1]):
        raise AssertionError("exotic_qi3 does not reconstruct to I/3")
    one = ((1, 0), (1, 0), (1, 0))
    if s3_lead(one) != 1 or exotic_qi3(one) != Fraction(2, 3):
        raise AssertionError("values at (1,1,1)")
    if kernel_value(s3_lead) != 3 or kernel_value(exotic_qi3) != 1:
        raise AssertionError("kernel values on s3 / exotic_qi3")
    if kernel_value(lambda v: Fraction(exotic3(tuple(z[0] for z in v)), 3)) != 2:
        raise AssertionError("kernel value of exotic3 / 3")
    return "nine-ray tomography reconstructs; s3 -> 0, exotic_qi3 -> I/3; kernel defect 3 (s3), 1 (exotic_qi3), 2 (exotic3/3) on unnormalised vectors"


def _parity_system(rays):
    rows, rhs = [], []
    for v in rays:
        a, b, c = v
        rows.append([Fraction(x) for x in (a * a, b * b, c * c, 2 * a * b, 2 * a * c, 2 * b * c)])
        rhs.append(Fraction(parity(v) * norm3(v)))
    return rows, rhs


def _consistent(rows, rhs):
    aug = [r + [b] for r, b in zip(rows, rhs)]
    return rank_exact(rows) == rank_exact(aug)


SIX_RAYS = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (3, 4, 0), (0, 3, 4), (0, 4, 3)]


def _parity_case():
    for v in SIX_RAYS:
        if not is_sphere_ray(v):
            raise AssertionError(f"{v} is not a sphere ray")
    rows, rhs = _parity_system(SIX_RAYS)
    if _consistent(rows, rhs):
        raise AssertionError("six-ray parity system is consistent")
    rows5, rhs5 = _parity_system(SIX_RAYS[:5])
    if not _consistent(rows5, rhs5):
        raise AssertionError("five-ray parity system is inconsistent")
    return "parity: six-ray system inconsistent (rank test), five-ray subsystem consistent"


def _real_tomography_case():
    rays = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (1, 1, 0), (1, 0, 1), (0, 1, 1)]
    rows = [[Fraction(x) for x in (a * a, b * b, c * c, 2 * a * b, 2 * a * c, 2 * b * c)]
            for a, b, c in rays]
    if rank_exact(rows) != 6:
        raise AssertionError("six real rays do not determine a symmetric form")
    vals = [Fraction(exotic3(v) * norm3(v), 3) for v in rays]
    coeffs = solve_exact(rows, vals)
    if coeffs is None:
        raise AssertionError("no form through the six exotic values")
    a, b, c = 1, 1, 1
    q = sum(x * y for x, y in zip(coeffs, (a * a, b * b, c * c, 2 * a * b, 2 * a * c, 2 * b * c)))
    target = Fraction(exotic3((1, 1, 1)) * norm3((1, 1, 1)), 3)
    if q == target:
        raise AssertionError("exotic matches its six-ray form at (1,1,1)")
    return (f"six real rays have rank 6; at (1,1,1) the six-ray form through exotic gives {q}, "
            f"exotic * N gives {target}")


def _oscillation_case():
    for m in range(60):
        if s3_real((9 * m + 1, 1, 1)) != 1 or s3_real((9 * m + 7, 1, 1)) != -1:
            raise AssertionError(f"oscillation fails at m = {m}")
    if s3_real((1, 0, 0)) != 0:
        raise AssertionError("s3(e_1)")
    return "s3(9m+1,1,1) = 1, s3(9m+7,1,1) = -1 for m < 60, s3(e_1) = 0"


def _cabello_case():
    if match_lean_cabello(CABELLO_BASES) != 18:
        raise AssertionError("Cabello ray count")
    r = positivity_gap(RHO2_TIMES_4, CABELLO_BASES)
    if (r["rays"], r["contexts"], r["witness"]) != (18, 9, -2):
        raise AssertionError(f"Cabello gap {r}")
    return (f"table equals the Lean CabelloParity contexts (after recoord) and H020 rays; "
            f"4 rho2 >= 0 on {r['rays']} Cabello rays, context sums 16, value {r['witness']} at (2,1,0,0)")


def _peres_case():
    rays = peres_rays()
    if len(rays) != 24:
        raise AssertionError("Peres ray count")
    bases = [b for b in combinations(rays, 4) if all(dot4(u, w) == 0 for u, w in combinations(b, 2))]
    if len(bases) != 24:
        raise AssertionError(f"{len(bases)} Peres bases")
    r = positivity_gap(RHO2_TIMES_4, bases)
    return f"24 Peres rays, 24 of 10626 four-subsets are bases, 4 rho2 >= 0, sums 16, witness {r['witness']}"


def _d2_case():
    vs = [v for v in product(range(-4, 5), repeat=2) if v != (0, 0)]
    pairs = 0
    for u, v in combinations(vs, 2):
        if u[0] * v[0] + u[1] * v[1] == 0:
            pairs += 1
            if binary(u) + binary(v) != 1:
                raise AssertionError(f"binary pair sum at {u, v}")
    gs = [((a, b), (c, d)) for a, b, c, d in product(range(-1, 2), repeat=4) if (a, b, c, d) != (0, 0, 0, 0)]
    gpairs = 0
    for u, v in combinations(gs, 2):
        ip = gadd(gmul(gconj(u[0]), v[0]), gmul(gconj(u[1]), v[1]))
        if ip == (0, 0):
            gpairs += 1
            if axis2(u) + axis2(v) != 2:
                raise AssertionError("axis pair sum")
    rows = [[Fraction(x) for x in (a * a, 2 * a * b, b * b)] for a, b in [(1, 0), (0, 1), (1, 1), (2, 1)]]
    rhs = [Fraction(binary(v) * (v[0] ** 2 + v[1] ** 2)) for v in [(1, 0), (0, 1), (1, 1), (2, 1)]]
    if _consistent(rows, rhs):
        raise AssertionError("binary is quadratic on four rays")
    return f"binary sums 1 on {pairs} pairs, axis function sums 2 on {gpairs} Gaussian pairs; four-ray system inconsistent"


def _valid_cases():
    return [("valid:real_frames", _real_frame_case),
            ("valid:real_s3_is_lead_s3", _real_lead_case),
            ("valid:gaussian_frames", _gauss_frame_case),
            ("valid:nine_ray_tomography", _tomography_case),
            ("valid:parity_six_rays", _parity_case),
            ("valid:real_six_ray_tomography", _real_tomography_case),
            ("valid:archimedean_oscillation", _oscillation_case),
            ("valid:cabello_positivity_gap", _cabello_case),
            ("valid:peres_positivity_gap", _peres_case),
            ("valid:dimension_two", _d2_case)]


# negative controls: each returns True when the defect is observed
def _neg_unsigned_s3():
    u, v = ((1, 0), (1, 0), (1, 0)), ((1, 0), (-1, 0), (0, 0))
    w = herm_cross(u, v)
    check_gauss_frame(u, v, w)
    total = sum(abs(s3_lead(x)) for x in (u, v, w))
    return total == 2, f"abs(s3) sums to {total} on a frame"


def s_split5(u):
    """The 5-adic analogue of s3 on Q(i)^3: 0 for even v_5(N), else +1 or -1 as the unit
    part of N is a square modulo 5 or not. 5 = (2 + i)(2 - i) splits in Z[i]."""
    u = check_gvec(u)
    k, a = v_p(gnorm3(u), 5)
    if k % 2 == 0:
        return 0
    return 1 if a % 5 in (1, 4) else -1


def _neg_split_prime():
    u, v, w = ((2, 1), (0, 0), (0, 0)), E[1], E[2]
    check_gauss_frame(u, v, w)
    total = s_split5(u) + s_split5(v) + s_split5(w)
    return total != 0, f"5-adic residual sums to {total} on the frame (2+i)e1, e2, e3"


def _neg_mod2_sign():
    u, v, w = (1, 1, 0), (1, -1, 0), (0, 0, 1)
    check_real_frame(u, v, w)
    if not all(any(x % 2 for x in y) for y in (u, v, w)):
        raise AssertionError("frame leaves the IsRay carrier")
    if sum(sgn(x) for x in (u, v, w)) != 0:
        raise AssertionError("sgn modulo 4 is not additive on the control frame")
    total = sum(sgn(x, modulus=2) for x in (u, v, w))
    return total != 0, f"pairSign modulo 2 sums to {total} on the IsRay frame {u}, {v}, {w}"


def _neg_parity_off_sphere():
    u, v, w = (1, 0, 1), (1, 0, -1), (0, 1, 0)
    check_real_frame(u, v, w)
    total = parity(u) + parity(v) + parity(w)
    return total != 1, f"parity sums to {total} on a frame of non-sphere rays"


def _negative_cases():
    return [("negative:unsigned_s3_not_additive", _neg_unsigned_s3),
            ("negative:split_prime_5_residual_not_additive", _neg_split_prime),
            ("negative:pair_sign_mod_2_not_additive", _neg_mod2_sign),
            ("negative:parity_off_sphere_not_additive", _neg_parity_off_sphere)]


def _peres_nine():
    """Nine Peres bases covering 18 distinct rays: orthogonal, but not the Cabello table."""
    rays = peres_rays()
    bases = [b for b in combinations(rays, 4) if all(dot4(u, w) == 0 for u, w in combinations(b, 2))]
    for chosen in combinations(bases, 9):
        if len({v for b in chosen for v in b}) == 18:
            return list(chosen)
    raise AssertionError("no nine Peres bases with 18 rays")


def _refusal_cases():
    forged = [list(b) for b in CABELLO_BASES]
    forged[0][2] = (1, 0, 1, 0)
    bad_rho = tuple(tuple(r) for r in ((0, -1, 0, 0), (-1, 2, 0, 1), (0, 0, 2, 0), (0, 1, 0, 1)))
    neg_rho = ((0, -2, 0, 0), (-2, 2, 0, 0), (0, 0, 2, 0), (0, 0, 0, 0))
    return [
        ("refusal:non_orthogonal_real_frame", lambda: check_real_frame((1, 0, 0), (1, 1, 0), (0, 0, 1))),
        ("refusal:zero_vector_in_frame", lambda: check_real_frame((0, 0, 0), (1, 0, 0), (0, 1, 0))),
        ("refusal:non_orthogonal_gaussian_frame",
         lambda: check_gauss_frame(E[0], ((1, 0), (0, 1), (0, 0)), E[2])),
        ("refusal:float_coordinate", lambda: s3_real((1.0, 1, 1))),
        ("refusal:bool_coordinate", lambda: s3_real((True, 1, 1))),
        ("refusal:fraction_coordinate", lambda: sgn((Fraction(1, 2), 1, 1))),
        ("refusal:wrong_length", lambda: s3_real((1, 1))),
        ("refusal:s3_of_zero", lambda: s3_real((0, 0, 0))),
        ("refusal:sgn_all_even", lambda: sgn((2, 0, 4))),
        ("refusal:forged_cabello_context", lambda: positivity_gap(RHO2_TIMES_4, forged)),
        ("refusal:wrong_trace_form", lambda: positivity_gap(bad_rho, CABELLO_BASES)),
        ("refusal:form_negative_on_a_ray", lambda: positivity_gap(neg_rho, CABELLO_BASES)),
        ("refusal:zero_ray_in_context",
         lambda: positivity_gap(RHO2_TIMES_4, [((0, 0, 0, 0), (0, 0, 1, 0), (0, 1, 0, 0), (1, 0, 0, 0))])),
        ("refusal:cabello_table_replaced_by_peres_bases", lambda: match_lean_cabello(_peres_nine())),
    ]


def run_cases():
    out = []
    for name, fn in _valid_cases():
        try:
            detail, ok = fn(), True
        except Exception as exc:  # a valid control that fails is a failure
            detail, ok = f"valid control failed: {type(exc).__name__}: {exc}", False
        out.append({"case": name, "expect": "accept", "ok": ok, "detail": detail})
    for name, fn in _negative_cases():
        try:
            ok, detail = fn()
        except Exception as exc:
            ok, detail = False, f"negative control crashed: {type(exc).__name__}: {exc}"
        out.append({"case": name, "expect": "break", "ok": ok, "detail": detail})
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
        counts = {k: sum(r["expect"] == k for r in res) for k in ("accept", "break", "refuse")}
        print(f"summary: {sum(r['ok'] for r in res)}/{len(res)} cases ok "
              f"({counts['accept']} valid accepted, {counts['break']} negative broke, "
              f"{counts['refuse']} adversarial refused) FINITE_COMPUTATION: {'PASS' if good else 'FAIL'}")
    return 0 if good else 1


if __name__ == "__main__":
    sys.exit(main())
