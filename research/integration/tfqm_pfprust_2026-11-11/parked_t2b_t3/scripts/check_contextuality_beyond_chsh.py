#!/usr/bin/env python3
"""Exact checks for contextuality beyond CHSH: the Fine converse on 2x2 pair data, Farkas,
L1-hull and noncontextual-fraction receipts, Cech coboundaries, parity cycles, the F2 parity
decision, Mermin operator signs and divisibility obstructions. Every figure is
FINITE_COMPUTATION.

Sources (read-only references, reconstructed from the stated claims; no legacy data file is
loaded and no legacy code is run):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/rust/src/finite_probability/
  bell_separator_extension.rs (caps, separator_intervals, split_triple, conditional_glue,
  construct_extension), bell_joint_extension.rs, cech_f2.rs (certify, rank),
  cabello_obstruction.rs (parity); code/rust/src/sheaf_theory/empirical_presheaf/lp.rs
  (verify_l1_defect_receipt) and model.rs (delta0, delta1, noncontextual_fraction,
  cech_quotient_defect); dag/derivations/35_foc035_observer_presheaf/tfq_2503 to tfq_2511 and
  tfq_2517 (instances and counts).
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120: code/rust/core_quantum_physics/src/
  finite_bell_extension.rs and code/rust/tests/core_quantum_physics/finite_bell_extension.rs
  (the isotropic box at visibility 3/5 and 1/2; the LP rows: positivity, normalisation and
  every marginal as a pair of inequalities; verify_farkas), pauli_context_table.rs (Mermin's
  table), contextuality_obstruction.rs (the Cabello and product scenarios).

The Lean module lean4/WitnessedDifference/ContextualityBeyondChsh.lean carries the general
statements (Fine converse, NCF 1 iff global section, strong contextuality iff NCF 0,
maximal-cover descent, odd holonomy forbids a joint measure, the gcd obstruction, the
Mermin signs). This script replays finite instances and supplied certificates; it does not
generate general Ax <= b certificates (that belongs to a separate LP-certificate module). Its
integer data for the Lean fixtures are compared with the literals in the Lean module.

Cases. fine_grid, fine_pr_variants, fine_random_ns (Fine converse), farkas_isotropic (PFP
v = 3/5 and v = 1/2), l1_hull_receipts (PR box, noisy boxes), ncf_packing_receipts (noisy
boxes, PR box), lean_fixture_literals, cech_coboundary, zero_cocycle_blind, parity_cycle_census
(56 cases), cech_f2_decision (Mermin-Peres, Cabello, product), underdetermination_k_adm,
arc_cover_counts, maximal_cover_families (tfq_2505 and tfq_2506 instance counts),
mermin_matrices, gcd_obstruction; and refusals. Expected values are checked with need(), which
raises CheckFailed and is not removed by `python3 -O`.

Named limits. The reported F2 dimension is the cokernel dimension of delta0 in the overlap
space of a degree-two cover (`coker_delta0_dim`), not a general Cech H^1. The L1 and NCF values
are certified only by the supplied primal and dual receipts (weak duality); no optimiser is
run. Over Q only: no real-valued statement.

Usage: python3 scripts/check_contextuality_beyond_chsh.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import random
import re
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
LEAN = ROOT / "lean4/WitnessedDifference/ContextualityBeyondChsh.lean"
PHI1_SCRIPT = ROOT / "scripts/check_cycle_balance_phi1.py"

_spec = importlib.util.spec_from_file_location("cycle_balance_phi1_for_contextuality", PHI1_SCRIPT)
_cb = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_cb)
phi1, verify_dual, rank_exact = _cb.phi1, _cb.verify_dual, _cb.rank_exact

FACET_MASKS = (1, 2, 4, 7, 8, 11, 13, 14)


class Refusal(Exception):
    """An input or a certificate was rejected."""


class CheckFailed(Exception):
    """An expected value of a valid control did not hold."""


def need(cond, detail=""):
    """Explicit check that is not removed by `python3 -O` (unlike `assert`)."""
    if not cond:
        raise CheckFailed(detail or "expected value does not hold")


def _exact(x, what):
    if type(x) not in (int, Fraction):
        raise Refusal(f"{what}: {x!r} is not an exact rational")
    return Fraction(x)


# ---------------------------------------------------------------- Bell scenario
# Cell i = 4 j + 2 a + b, context j = 2 x + y (A_x, B_y); joint m has bits A0, A1, B0, B1.
def agrees(m, i):
    j, c = divmod(i, 4)
    x, y = divmod(j, 2)
    a, b = divmod(c, 2)
    return (m >> x) & 1 == a and (m >> (2 + y)) & 1 == b


def project(W):
    if len(W) != 16:
        raise Refusal("joint law: 16 weights required")
    W = [_exact(w, "joint weight") for w in W]
    return [sum(W[m] for m in range(16) if agrees(m, i)) for i in range(16)]


def validate_pairs(p, mass=1):
    if len(p) != 16:
        raise Refusal("pair data: 16 cells required")
    p = [_exact(x, "pair cell") for x in p]
    if any(x < 0 for x in p):
        raise Refusal("pair data: negative cell")
    if any(sum(p[4 * j:4 * j + 4]) != mass for j in range(4)):
        raise Refusal("pair data: context mass differs")
    if p[2] + p[3] != p[6] + p[7] or p[10] + p[11] != p[14] + p[15]:
        raise Refusal("pair data: A marginal signals")
    if p[1] + p[3] != p[9] + p[11] or p[5] + p[7] != p[13] + p[15]:
        raise Refusal("pair data: B marginal signals")
    return p


def corr(p, j):
    return p[4 * j] - p[4 * j + 1] - p[4 * j + 2] + p[4 * j + 3]


def facet(p, mask):
    return sum(-corr(p, j) if mask >> j & 1 else corr(p, j) for j in range(4))


def caps(p, y, b):
    u, v = p[4 * y + 2 + b], p[4 * (2 + y) + 2 + b]
    w = p[4 * y + b] + u
    return max(0, u + v - w), min(u, v), u, v, w


def separator(p):
    lo = [caps(p, y, 0)[0] + caps(p, y, 1)[0] for y in range(2)]
    hi = [caps(p, y, 0)[1] + caps(p, y, 1)[1] for y in range(2)]
    return lo, hi, max(lo), min(hi)


def split_triple(p, y, r):
    """Triple law T[s][b] on (A0, A1, B_y), s = a0 + 2 a1."""
    lo0, hi0 = caps(p, y, 0)[:2]
    lo1, hi1 = caps(p, y, 1)[:2]
    if not (lo0 + lo1 <= r <= hi0 + hi1):
        raise Refusal("separator outside the setting interval")
    t0 = max(lo0, r - hi1)
    ts = (t0, r - t0)
    T = [[None, None] for _ in range(4)]
    for b in range(2):
        _, _, u, v, w = caps(p, y, b)
        t = ts[b]
        T[0][b], T[1][b], T[2][b], T[3][b] = w - u - v + t, u - t, v - t, t
    if any(T[s][b] < 0 for s in range(4) for b in range(2)):
        raise Refusal("split triple has a negative cell")
    return T


def conditional_glue(T0, T1):
    q = [T0[s][0] + T0[s][1] for s in range(4)]
    if any(q[s] != T1[s][0] + T1[s][1] for s in range(4)):
        raise Refusal("triple separator marginals differ")
    return [Fraction(0) if q[m % 4] == 0 else
            T0[m % 4][(m >> 2) & 1] * T1[m % 4][(m >> 3) & 1] / q[m % 4] for m in range(16)]


def construct_extension(p, mass=1):
    """Fine converse: an exact joint law, or the first violated facet (mask, value)."""
    p = validate_pairs(p, mass)
    lo, hi, r, rmax = separator(p)
    if r > rmax:
        for mask in FACET_MASKS:
            if facet(p, mask) > 2 * mass:
                return {"kind": "violation", "mask": mask, "value": facet(p, mask)}
        raise Refusal("empty interval without a facet violation")
    W = conditional_glue(split_triple(p, 0, r), split_triple(p, 1, r))
    verify_extension(p, W, mass)
    return {"kind": "extension", "separator": r, "weights": W}


def verify_extension(p, W, mass=1):
    if any(_exact(w, "joint weight") < 0 for w in W) or sum(W) != mass:
        raise Refusal("joint law: negative or wrong mass")
    if project(W) != list(p):
        raise Refusal("joint witness does not project to the pair data")


def glue_scaled(p):
    """The division-free construction of the Lean module (`glue`, `Kscale`): integer data in,
    integer weights at scale K out."""
    lo, hi, r, _ = separator(p)
    T = [split_triple(p, y, r) for y in range(2)]
    q = [T[0][s][0] + T[0][s][1] for s in range(4)]
    qq = [1 if x == 0 else x for x in q]
    K = qq[0] * qq[1] * qq[2] * qq[3]
    M = [K // qq[s] for s in range(4)]
    return K, [T[0][m % 4][(m >> 2) & 1] * T[1][m % 4][(m >> 3) & 1] * M[m % 4]
               for m in range(16)]


def pr_variant(mask, scale=1):
    """Context j anticorrelated exactly when bit j of mask is set; cells 1/2 (scaled)."""
    return [Fraction(scale, 2) if ((i % 4) // 2 == i % 2) != bool(mask >> (i // 4) & 1) else 0
            for i in range(16)]


def isotropic(v):
    """PFP isotropic box: (1 + v)/4 on outcome pairs of parity x y, (1 - v)/4 elsewhere."""
    return [(1 + v) / 4 if ((i % 4) // 2 ^ i % 2) == ((i // 4) // 2 & (i // 4) % 2) else (1 - v) / 4
            for i in range(16)]


def supported(e, m):
    return all(e[i] > 0 for i in range(16) if agrees(m, i))


# ---------------------------------------------------------------- Farkas replay (PFP rows)
def farkas_rows(e):
    """PFP FiniteBellProblem rows over 16 vertex weights: -x_g <= 0, normalisation as two
    inequalities, then each marginal as two inequalities."""
    rows, rhs = [], []
    for g in range(16):
        rows.append([-1 if h == g else 0 for h in range(16)]); rhs.append(Fraction(0))
    rows.append([1] * 16); rhs.append(Fraction(1))
    rows.append([-1] * 16); rhs.append(Fraction(-1))
    for i in range(16):
        col = [1 if agrees(g, i) else 0 for g in range(16)]
        rows.append(col); rhs.append(e[i])
        rows.append([-x for x in col]); rhs.append(-e[i])
    return rows, rhs


def verify_farkas(rows, rhs, eta):
    if len(eta) != len(rows):
        raise Refusal("Farkas: wrong number of multipliers")
    eta = [_exact(x, "multiplier") for x in eta]
    if any(x < 0 for x in eta):
        raise Refusal("Farkas: negative multiplier")
    if any(sum(r[c] * x for r, x in zip(rows, eta)) != 0 for c in range(len(rows[0]))):
        raise Refusal("Farkas: nonzero combination")
    if not sum(b * x for b, x in zip(rhs, eta)) < 0:
        raise Refusal("Farkas: bound is not negative")


def chsh_farkas(e, mask=8):
    """Multipliers from a facet: sum_i beta_i (marginal rows) + 2 (normalisation) + slack."""
    beta = [Fraction(0)] * 16
    for i in range(16):
        j, c = divmod(i, 4)
        s = 1 if (c // 2 == c % 2) else -1
        beta[i] = Fraction(-s if mask >> j & 1 else s)
    # On vertices f(g) = beta . (V x_g) <= 2. Combination: (2 - f(g)) on -x_g <= 0, 2 on
    # 1.x <= 1, and |beta_i| on the marginal row whose left side is -beta_i (V x)_i; the
    # columns cancel and the right sides sum to 2 - beta . e < 0 when the facet is violated.
    eta = [Fraction(0)] * (16 + 2 + 32)
    for g in range(16):
        eta[g] = 2 - sum(beta[i] for i in range(16) if agrees(g, i))
    eta[16] = Fraction(2)
    for i in range(16):
        if beta[i] > 0:
            eta[18 + 2 * i + 1] = beta[i]      # -(V x)_i <= -e_i
        else:
            eta[18 + 2 * i] = -beta[i]         # (V x)_i <= e_i
    return eta


# ---------------------------------------------------------------- L1 hull receipts
def det_column(g):
    return [Fraction(1) if agrees(g, i) else Fraction(0) for i in range(16)]


def verify_l1_receipt(gens, target, c, y, z, defect):
    k, m = len(gens), len(target)
    c = [_exact(x, "coefficient") for x in c]
    y = [_exact(x, "dual") for x in y]
    z, defect = _exact(z, "offset"), _exact(defect, "defect")
    if len(c) != k or len(y) != m:
        raise Refusal("L1 receipt: wrong shape")
    if any(x < 0 for x in c) or sum(c) != 1:
        raise Refusal("L1 receipt: coefficients not in the simplex")
    resid = [target[i] - sum(gens[g][i] * c[g] for g in range(k)) for i in range(m)]
    if sum(abs(r) for r in resid) != defect:
        raise Refusal("L1 receipt: residual norm differs from the defect")
    if any(abs(v) > 1 for v in y):
        raise Refusal("L1 receipt: dual outside the box")
    if any(sum(y[i] * gens[g][i] for i in range(m)) + z > 0 for g in range(k)):
        raise Refusal("L1 receipt: dual not below a generator")
    if sum(y[i] * target[i] for i in range(m)) + z != defect:
        raise Refusal("L1 receipt: nonzero duality gap")
    return defect


ONE_VIOLATION = [g for g in range(16)
                 if sum(1 for i in range(16) if agrees(g, i) and pr_variant(8)[i] == 0) == 1]
PR_SIGN = [Fraction(1) if pr_variant(8)[i] > 0 else Fraction(-1) for i in range(16)]


def bell_l1(e):
    """Supplied receipt: uniform on the one-violation assignments; y = +-1 on the PR support,
    offset -2 (a facet as dual)."""
    gens = [det_column(g) for g in range(16)]
    c = [Fraction(1, 8) if g in ONE_VIOLATION else Fraction(0) for g in range(16)]
    resid = [e[i] - sum(gens[g][i] * c[g] for g in range(16)) for i in range(16)]
    d = sum(abs(r) for r in resid)
    if d == 0:
        return verify_l1_receipt(gens, e, c, [0] * 16, 0, 0)
    return verify_l1_receipt(gens, e, c, PR_SIGN, -2, d)


# ---------------------------------------------------------------- NCF packing receipts
def verify_ncf_receipt(e, b, beta, value):
    """b feasible (b >= 0, M b <= e), beta >= 0 with M^T beta >= 1, and e . beta = 1.b."""
    b = [_exact(x, "packing weight") for x in b]
    beta = [_exact(x, "dual weight") for x in beta]
    if len(b) != 16 or len(beta) != 16:
        raise Refusal("NCF receipt: wrong shape")
    if any(x < 0 for x in b) or any(x < 0 for x in beta):
        raise Refusal("NCF receipt: negative entry")
    if any(sum(b[g] for g in range(16) if agrees(g, i)) > e[i] for i in range(16)):
        raise Refusal("NCF receipt: packing exceeds the model")
    if any(sum(beta[i] for i in range(16) if agrees(g, i)) < 1 for g in range(16)):
        raise Refusal("NCF receipt: dual does not cover an assignment")
    if sum(b) != value or sum(x * y for x, y in zip(e, beta)) != value:
        raise Refusal("NCF receipt: primal and dual values differ")
    return value


# ---------------------------------------------------------------- Cech cochains (binary)
def sections(ctx):
    return list(itertools.product((0, 1), repeat=len(ctx)))


def marginalize(ctx, dist, sub):
    out = {s: Fraction(0) for s in sections(sub)}
    for s, w in zip(sections(ctx), dist):
        out[tuple(s[ctx.index(v)] for v in sub)] += w
    return [out[s] for s in sections(sub)]


def nerve_pairs(ctxs):
    return [(i, j) for i in range(len(ctxs)) for j in range(i + 1, len(ctxs))
            if set(ctxs[i]) & set(ctxs[j])]


def overlap(ctxs, i, j):
    return sorted(set(ctxs[i]) & set(ctxs[j]))


def delta0(ctxs, alpha):
    return {(i, j): [r - l for l, r in zip(marginalize(ctxs[i], alpha[i], overlap(ctxs, i, j)),
                                           marginalize(ctxs[j], alpha[j], overlap(ctxs, i, j)))]
            for i, j in nerve_pairs(ctxs)}


def delta1(ctxs, beta):
    pairs = nerve_pairs(ctxs)
    out = {}
    for (i, j) in pairs:
        for k in range(j + 1, len(ctxs)):
            tri = sorted(set(ctxs[i]) & set(ctxs[j]) & set(ctxs[k]))
            if not tri:
                continue
            t = lambda a, b: marginalize(overlap(ctxs, a, b), beta[(a, b)], tri)
            out[(i, j, k)] = [x - y + z for x, y, z in zip(t(j, k), t(i, k), t(i, j))]
    return out


def delta0_matrix(ctxs):
    cols = []
    for i, c in enumerate(ctxs):
        for k in range(len(sections(c))):
            alpha = [[Fraction(0)] * len(sections(cc)) for cc in ctxs]
            alpha[i][k] = Fraction(1)
            d = delta0(ctxs, alpha)
            cols.append([x for pair in nerve_pairs(ctxs) for x in d[pair]])
    return [list(r) for r in zip(*cols)]


BELL_CTXS = [[0, 2], [0, 3], [1, 2], [1, 3]]   # a b, a b', a' b, a' b'


def bell_cochain(e):
    """Pair data in the Bell cell order, read as a 0-cochain on BELL_CTXS."""
    return [[e[4 * j + 2 * a + b] for a in (0, 1) for b in (0, 1)] for j in range(4)]


# ---------------------------------------------------------------- F2 parity decision
def f2_rank(rows, ncols):
    a = [list(r) for r in rows]
    if any(len(r) != ncols or any(x not in (0, 1) for x in r) for r in a):
        raise Refusal("binary rectangular matrix required")
    k = 0
    for j in range(ncols):
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [x ^ y for x, y in zip(a[i], a[k])]
        k += 1
    return k


def f2_solve(rows, rhs, n):
    a = [list(r) + [b] for r, b in zip(rows, rhs)]
    piv, k = [], 0
    for j in range(n):
        p = next((i for i in range(k, len(a)) if a[i][j]), None)
        if p is None:
            continue
        a[k], a[p] = a[p], a[k]
        for i in range(len(a)):
            if i != k and a[i][j]:
                a[i] = [x ^ y for x, y in zip(a[i], a[k])]
        piv.append(j)
        k += 1
    if any(not any(r[:n]) and r[n] for r in a):
        return None
    g = [0] * n
    for i, j in enumerate(piv):
        g[j] = a[i][n]
    return g


def cech_f2(n, ctxs, targets):
    """Degree-two binary cover with parity targets: local affine sections, overlap system
    delta0 u = b over F2. Reports ranks, the character pairing and coker_delta0_dim."""
    if n == 0 or not ctxs or len(ctxs) != len(targets) or any(t not in (0, 1) for t in targets):
        raise Refusal("nonempty binary context system required")
    for c in ctxs:
        if len(c) < 2 or len(set(c)) != len(c) or any(not 0 <= r < n for r in c):
            raise Refusal("distinct in-range context variables required")
    if any(sum(r in c for c in ctxs) != 2 for r in range(n)):
        raise Refusal("degree-two cover required")
    off = [0]
    for c in ctxs:
        off.append(off[-1] + len(c) - 1)
    dim = off[-1]
    rows, disc = [], []
    for i in range(len(ctxs)):
        for j in range(i + 1, len(ctxs)):
            for r in sorted(set(ctxs[i]) & set(ctxs[j])):
                row, b = [0] * dim, 0
                for c_idx in (i, j):
                    ctx, pos = ctxs[c_idx], ctxs[c_idx].index(r)
                    for u in range(1, len(ctx)):
                        if pos == 0 or pos == u:
                            row[off[c_idx] + u - 1] ^= 1
                    if pos == 0:
                        b ^= targets[c_idx]
                rows.append(row); disc.append(b)
    inc = [[int(r in c) for r in range(n)] for c in ctxs]
    char = [sum(r[j] for r in rows) % 2 for j in range(dim)]
    if any(char):
        raise Refusal("character does not annihilate the image")
    rd, ra = f2_rank(rows, dim), f2_rank([r + [b] for r, b in zip(rows, disc)], dim + 1)
    g = f2_solve(inc, targets, n)
    if g is not None and any(sum(g[r] for r in c) % 2 != t for c, t in zip(ctxs, targets)):
        raise Refusal("global section does not meet the targets")
    if (g is None) != (rd != ra):
        raise Refusal("overlap system and incidence system disagree")
    return {"incidence_rank": f2_rank(inc, n), "delta0_rank": rd, "delta0_augmented_rank": ra,
            "pairing": sum(disc) % 2, "coker_delta0_dim": len(rows) - rd, "global_section": g}


MP_CTXS = [[0, 1, 2], [3, 4, 5], [6, 7, 8], [0, 3, 6], [1, 4, 7], [2, 5, 8]]
CABELLO = [[2, 9, 15, 17], [4, 7, 13, 17], [5, 6, 13, 15], [0, 3, 9, 16], [0, 6, 10, 14],
           [1, 5, 11, 14], [1, 7, 8, 12], [2, 8, 11, 16], [3, 4, 10, 12]]


# ---------------------------------------------------------------- Pauli matrices over Z[i]
I2 = [[(1, 0), (0, 0)], [(0, 0), (1, 0)]]
PX = [[(0, 0), (1, 0)], [(1, 0), (0, 0)]]
PY = [[(0, 0), (0, -1)], [(0, 1), (0, 0)]]
PZ = [[(1, 0), (0, 0)], [(0, 0), (-1, 0)]]
LETTER = {"I": I2, "X": PX, "Y": PY, "Z": PZ}


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def kron(A, B):
    return [[gmul(A[i // 2][j // 2], B[i % 2][j % 2]) for j in range(4)] for i in range(4)]


def mmul(A, B):
    n = len(A)
    return [[(sum(gmul(A[i][k], B[k][j])[0] for k in range(n)),
              sum(gmul(A[i][k], B[k][j])[1] for k in range(n))) for j in range(n)] for i in range(n)]


def adjoint(A):
    return [[(A[j][i][0], -A[j][i][1]) for j in range(len(A))] for i in range(len(A))]


ID4 = [[(1, 0) if i == j else (0, 0) for j in range(4)] for i in range(4)]
NEG4 = [[(-1, 0) if i == j else (0, 0) for j in range(4)] for i in range(4)]
MERMIN = ["XI", "IX", "XX", "IY", "YI", "YY", "XY", "YX", "ZZ"]


# ---------------------------------------------------------------- Lean literals
def lean_literal(name):
    text = LEAN.read_text(encoding="utf-8")
    m = re.search(r"^def " + re.escape(name) + r" : Nat → Int := fn \[([^\]]*)\]", text, re.M)
    if not m:
        raise Refusal(f"Lean literal {name} not found")
    return [int(x) for x in m.group(1).split(",")]


# ---------------------------------------------------------------- cases
def _valid_cases():
    def fine_grid():
        count = 0
        for i in range(16):
            for j in range(16):
                for w in (Fraction(1, 7), Fraction(2, 5)):
                    law = [Fraction(0)] * 16
                    law[i] += w
                    law[j] += 1 - w
                    p = project(law)
                    r = construct_extension(p)
                    need(r["kind"] == "extension", r)
                    need(all(facet(p, mk) <= 2 for mk in FACET_MASKS))
                    D = 35
                    pint = [int(x * D) for x in p]
                    K, Wint = glue_scaled(pint)
                    need(K > 0 and min(Wint) >= 0 and project(Wint) == [K * x for x in pint])
                    count += 1
        return f"{count} pair mixtures extended; scaled glue reproduces K p"

    def fine_pr_variants():
        out = []
        for mask in FACET_MASKS:
            p = pr_variant(mask)
            r = construct_extension(p)
            need(r["kind"] == "violation" and r["mask"] == mask and r["value"] == 4, r)
            lo, hi, a, b = separator(p)
            need(a > b)
            out.append(mask)
        return f"masks {out}: disjoint intervals, own facet value 4"

    def fine_random_ns():
        rnd = random.Random(14)
        meet = miss = 0
        for _ in range(3000):
            W0 = [rnd.randint(0, 1) * rnd.randint(0, 1) for _ in range(16)]
            p = project(W0)
            D = sum(W0)
            for mask in FACET_MASKS:
                c = rnd.randint(0, 1) * rnd.randint(0, 1) * rnd.randint(0, 3)
                for i, x in enumerate(pr_variant(mask, 2)):
                    p[i] += c * x
                D += 2 * c
            if D == 0:
                continue
            ok = all(facet(p, mk) <= 2 * D for mk in FACET_MASKS)
            lo, hi, a, b = separator(p)
            need(ok == (a <= b), (p, ok))
            r = construct_extension(p, D)
            need((r["kind"] == "extension") == ok)
            if ok:
                pint = [int(x) for x in p]
                K, Wint = glue_scaled(pint)
                need(project(Wint) == [K * x for x in pint])
                meet += 1
            else:
                miss += 1
        need(meet > 100 and miss > 100, (meet, miss))
        return f"{meet} extended, {miss} with a violated facet; facets <=> intervals meet"

    def farkas_isotropic():
        e = isotropic(Fraction(3, 5))
        validate_pairs(e)
        need(all(supported(e, g) for g in range(16)))
        need(facet(e, 8) == Fraction(12, 5))
        rows, rhs = farkas_rows(e)
        eta = chsh_farkas(e)
        verify_farkas(rows, rhs, eta)
        bound = sum(b * x for b, x in zip(rhs, eta))
        h = isotropic(Fraction(1, 2))
        r = construct_extension(h)
        need(r["kind"] == "extension")
        responses = [(g & 1, g >> 1 & 1, g >> 2 & 1, g >> 3 & 1) for g in range(16)
                     if r["weights"][g] != 0]
        return (f"v=3/5: 16 supported, CHSH 12/5, Farkas bound {bound}; v=1/2: local model "
                f"with {len(responses)} response functions")

    def l1_hull_receipts():
        pr = pr_variant(8)
        d_pr = bell_l1(pr)
        d_q = bell_l1(isotropic(Fraction(3, 4)))
        d_h = bell_l1(isotropic(Fraction(1, 2)))
        need((d_pr, d_q, d_h) == (2, 1, 0), (d_pr, d_q, d_h))
        return "PR box defect 2; noisy lambda=1/4 defect 1 (positive); lambda=1/2 defect 0"

    def ncf_packing_receipts():
        quarter = isotropic(Fraction(3, 4))
        half = isotropic(Fraction(1, 2))
        b = [Fraction(1, 16) if g in ONE_VIOLATION else Fraction(0) for g in range(16)]
        off = [Fraction(0) if pr_variant(8)[i] > 0 else Fraction(1) for i in range(16)]
        first = [Fraction(1) if i < 4 else Fraction(0) for i in range(16)]
        v1 = verify_ncf_receipt(quarter, b, off, Fraction(1, 2))
        v2 = verify_ncf_receipt(half, [2 * x for x in b], first, Fraction(1))
        need(project([2 * x for x in b]) == half)
        pr = pr_variant(8)
        need(not any(supported(pr, g) for g in range(16)))
        need(all(supported(quarter, g) and supported(half, g) for g in range(16)))
        return f"NCF(lambda=1/4) = {v1}, NCF(lambda=1/2) = {v2} (global section), |G(PR)| = 0"

    def lean_fixture_literals():
        quarter = [int(16 * x) for x in isotropic(Fraction(3, 4))]
        half = [int(16 * x) for x in isotropic(Fraction(1, 2))]
        iso35 = [int(20 * x) for x in isotropic(Fraction(3, 5))]
        pr = [int(2 * x) for x in pr_variant(8)]
        onev = [1 if g in ONE_VIOLATION else 0 for g in range(16)]
        off = [0 if x > 0 else 1 for x in pr]
        arcw = [1 if g in (0, 9) else 0 for g in range(16)]
        need(lean_literal("noisyQuarter") == quarter)
        need(lean_literal("noisyHalf") == half)
        need(lean_literal("iso35") == iso35)
        need(lean_literal("prBox") == pr)
        need(lean_literal("oneViolation") == onev)
        need(lean_literal("offSupport") == off)
        need(lean_literal("firstContext") == [1] * 4 + [0] * 12)
        need(lean_literal("arcWeight") == arcw)
        need(lean_literal("arcModel") == project(arcw))
        return "nine Lean literals match the tables and receipts built here"

    def cech_coboundary():
        d1d0 = []
        for ctxs in (BELL_CTXS, [[0, 1], [0, 2], [0, 3]]):
            rnd = random.Random(5)
            alpha = [[Fraction(rnd.randint(-3, 3)) for _ in sections(c)] for c in ctxs]
            d1 = delta1(ctxs, delta0(ctxs, alpha))
            need(all(x == 0 for v in d1.values() for x in v))
            d1d0.append(len(d1))
        need(d1d0 == [0, 1], d1d0)
        star = [[0, 1], [0, 2], [0, 3]]
        beta = {pair: [Fraction(0), Fraction(0)] for pair in nerve_pairs(star)}
        beta[(0, 1)] = [Fraction(1), Fraction(0)]
        need(delta1(star, beta)[(0, 1, 2)] == [1, 0])
        need(all(x == 0 for v in delta0(BELL_CTXS, bell_cochain(pr_variant(8))).values() for x in v))
        sig = [[Fraction(1), 0, 0, 0], [0, 0, Fraction(1), 0],
               [Fraction(1, 4)] * 4, [Fraction(1, 4)] * 4]
        need(delta0(BELL_CTXS, sig)[(0, 1)] != [0, 0])
        d0 = delta0_matrix(BELL_CTXS)
        omega = [Fraction(1), Fraction(1)] + [Fraction(0)] * 6
        r = phi1(d0, omega)
        y = [1, 1, -1, -1, 1, 1, -1, -1]
        verify_dual(d0, omega, y, 2)
        rnd = random.Random(9)
        shift = [Fraction(rnd.randint(-2, 2)) for _ in range(len(d0[0]))]
        omega2 = [w - sum(row[k] * shift[k] for k in range(len(shift))) for w, row in zip(omega, d0)]
        r2 = phi1(d0, omega2)
        need(r["value"] == r2["value"] == 2 and r["status"] == r2["status"] == "CERTIFIED")
        return "delta1 delta0 = 0 (Bell: no triple; star: one triple); PR has delta0 e = 0; Phi1 = 2, invariant"

    def zero_cocycle_blind():
        pr = pr_variant(8)
        validate_pairs(pr)
        need(all(x == 0 for v in delta0(BELL_CTXS, bell_cochain(pr)).values() for x in v))
        need(not any(supported(pr, g) for g in range(16)))
        need(construct_extension(pr)["kind"] == "violation")
        return "PR box: delta0 e = 0, G(e) empty, facet 8 at 4"

    def parity_cycle_census():
        cases = 0
        for n in (3, 4, 5):
            ctxs = [[i, (i + 1) % n] for i in range(n)]
            for t in itertools.product((0, 1), repeat=n):
                h = sum(t) % 2
                G = [g for g in itertools.product((0, 1), repeat=n)
                     if all(g[i] ^ g[(i + 1) % n] == t[i] for i in range(n))]
                need(len(G) == (2 if h == 0 else 0))
                U1, U2 = list(range(n - 1)), list(range(1, n))
                def S(U):
                    return [s for s in itertools.product((0, 1), repeat=len(U))
                            if all(s[U.index(i)] ^ s[U.index((i + 1) % n)] == t[i]
                                   for i in range(n) if i in U and (i + 1) % n in U)]
                fams = [(a, b) for a in S(U1) for b in S(U2) if a[1:] == b[:-1]]
                glue = [len([g for g in G if g[:-1] == a and g[1:] == b]) for a, b in fams]
                need(len(fams) == 2 and glue == ([1, 1] if h == 0 else [0, 0]))
                if h == 0:
                    dist = [[Fraction(0)] * 4 for _ in ctxs]
                    for g in G:
                        for k, c in enumerate(ctxs):
                            dist[k][2 * g[c[0]] + g[c[1]]] += Fraction(1, 2)
                    need(all(d[2 * a + b] == (Fraction(1, 2) if a ^ b == t[k] else 0)
                               for k, d in enumerate(dist) for a in (0, 1) for b in (0, 1)))
                cases += 1
        need(cases == 56)
        return "56 cases: |G| in {2, 0}, 2 families each, NCF 1 by a global section or 0 by G empty"

    def cech_f2_decision():
        mp = cech_f2(9, MP_CTXS, [0, 0, 0, 0, 0, 1])
        need((mp["incidence_rank"], mp["delta0_rank"], mp["delta0_augmented_rank"]) == (5, 8, 9))
        need(mp["pairing"] == 1 and mp["coker_delta0_dim"] == 1 and mp["global_section"] is None)
        masks = [sum(1 << r for r in c) for c in MP_CTXS]
        need(not any(all(bin(g & a).count("1") % 2 == b
                           for a, b in zip(masks, [0, 0, 0, 0, 0, 1])) for g in range(512)))
        z = cech_f2(9, MP_CTXS, [0] * 6)
        need(z["global_section"] == [0] * 9 and z["pairing"] == 0)
        nz = cech_f2(9, MP_CTXS, [1, 0, 0, 1, 0, 0])
        need(nz["global_section"] is not None and nz["pairing"] == 0)
        cab = cech_f2(18, CABELLO, [1] * 9)
        need(cab["pairing"] == 1 and cab["global_section"] is None)
        prod = cech_f2(4, BELL_CTXS, [1, 1, 1, 1])
        need(prod["global_section"] is not None)
        need(all(sum([1, 1, 0, 0][r] for r in c) % 2 == 1 for c in BELL_CTXS))
        return "Mermin-Peres ranks (5, 8, 9), pairing 1, coker 1, 512 rejected; Cabello obstructed; product solved"

    def underdetermination_k_adm():
        pr = pr_variant(8)
        need(bell_l1(pr) == 2)
        sub = [[Fraction(1) if agrees(g, i) else 0 for i in range(8)] for g in range(16)]
        c = [Fraction(0)] * 16
        c[0] = c[13] = Fraction(1, 2)
        verify_l1_receipt(sub, pr[:8], c, [0] * 8, 0, 0)
        need(all(x == 0 for v in delta0(BELL_CTXS, bell_cochain(pr)).values() for x in v))
        validate_pairs(pr)
        return "K: Bell cover defect 2, sub-cover {ab, ab'} defect 0; Adm: NC polytope 2, NS polytope 0"

    def arc_cover_counts():
        e = project([Fraction(1, 2) if g in (0, 9) else 0 for g in range(16)])
        ctx = {(x, y): [(a, b) for a in (0, 1) for b in (0, 1) if e[4 * (2 * x + y) + 2 * a + b] > 0]
               for x in (0, 1) for y in (0, 1)}
        S1 = [(a0, a1, b0) for a0, a1, b0 in itertools.product((0, 1), repeat=3)
              if (a0, b0) in ctx[0, 0] and (a1, b0) in ctx[1, 0]]
        S2 = [(a1, b0, b1) for a1, b0, b1 in itertools.product((0, 1), repeat=3)
              if (a1, b0) in ctx[1, 0] and (a1, b1) in ctx[1, 1]]
        fams = [(s, t) for s in S1 for t in S2 if s[1:] == t[:2]]
        G = [g for g in range(16) if supported(e, g)]
        glue = [sum(1 for g in G if (g & 1, g >> 1 & 1, g >> 2 & 1) == s and
                    (g >> 1 & 1, g >> 2 & 1, g >> 3 & 1) == t) for s, t in fams]
        need(len(fams) == 4 and sorted(glue) == [0, 0, 1, 1] and G == [0, 9])
        return "4 matching families, 2 glue, 2 do not; |G(e)| = 2, NCF 1"

    def maximal_cover_families():
        """tfq_2506 / tfq_2505 instances: matching families of supported local sections on the
        maximal Bell cover, their gluings, |G(e)| and NCF = 2 lambda."""
        def families(e):
            out = []
            for cells in itertools.product(*[range(4 * j, 4 * j + 4) for j in range(4)]):
                if any(e[i] == 0 for i in cells):
                    continue
                a = {}
                ok = True
                for i in cells:
                    j, c = divmod(i, 4)
                    for var, val in ((("A", j // 2), c // 2), (("B", j % 2), c % 2)):
                        ok = ok and a.setdefault(var, val) == val
                if ok:
                    out.append(cells)
            return out
        def gluings(fam):
            return [g for g in range(16) if all(agrees(g, i) for i in fam)]
        pr, half = pr_variant(8), isotropic(Fraction(1, 2))
        need(families(pr) == [])
        fh = families(half)
        need(len(fh) == 16 and all(len(gluings(f)) == 1 for f in fh), len(fh))
        for lam in (Fraction(1, 4), Fraction(1, 2)):
            e = isotropic(1 - lam)
            need(sum(1 for g in range(16) if supported(e, g)) == 16)
        return ("PR box: 0 matching families; noisy lambda=1/2: 16 families, one gluing each; "
                "|G| = 16 at lambda = 1/4 and 1/2; NCF = 2 lambda by the packing receipts")

    def mermin_matrices():
        ops = [kron(LETTER[w[0]], LETTER[w[1]]) for w in MERMIN]
        need(all(adjoint(A) == A and mmul(A, A) == ID4 for A in ops))
        signs = []
        for c in MP_CTXS:
            for i in c:
                for j in c:
                    need(mmul(ops[i], ops[j]) == mmul(ops[j], ops[i]))
            P = mmul(mmul(ops[c[0]], ops[c[1]]), ops[c[2]])
            need(P in (ID4, NEG4))
            signs.append(1 if P == ID4 else -1)
        need(signs == [1, 1, 1, 1, 1, -1], signs)
        return "9 Hermitian involutions, contexts commute, products +I +I +I / +I +I -I"

    def gcd_obstruction():
        def degrees(cs, n):
            return [sum(c.count(r) for c in cs) for r in range(n)]
        def g(cs, n):
            out = 0
            for d in degrees(cs, n):
                out = __import__("math").gcd(out, d)
            return out
        def has_valuation(cs, n):
            return any(all(sum(v[r] for r in c) == 1 for c in cs)
                       for v in itertools.product((0, 1), repeat=n))
        tri = [[0, 2], [0, 1], [1, 2]]
        quad = [[0, 1, 2], [0, 1, 3], [0, 2, 3], [1, 2, 3]]
        even = [[0, 1, 2, 3], [0, 1, 2, 3]]
        inc = [[0], [0], [1], [0, 1]]
        need((g(tri, 3), len(tri) % g(tri, 3), has_valuation(tri, 3)) == (2, 1, False))
        need((g(quad, 4), len(quad) % 3, has_valuation(quad, 4)) == (3, 1, False))
        need(degrees(quad, 4)[0] % 2 == 1)
        need((g(even, 4), len(even) % 2, has_valuation(even, 4)) == (2, 0, True))
        need((g(inc, 2), has_valuation(inc, 2)) == (1, False))
        return "triangle gcd 2, triples gcd 3 (odd degrees), even control solvable, gcd test one-sided"

    return [("valid:fine_grid", fine_grid), ("valid:fine_pr_variants", fine_pr_variants),
            ("valid:fine_random_ns", fine_random_ns), ("valid:farkas_isotropic", farkas_isotropic),
            ("valid:l1_hull_receipts", l1_hull_receipts),
            ("valid:ncf_packing_receipts", ncf_packing_receipts),
            ("valid:lean_fixture_literals", lean_fixture_literals),
            ("valid:cech_coboundary", cech_coboundary), ("valid:zero_cocycle_blind", zero_cocycle_blind),
            ("valid:parity_cycle_census", parity_cycle_census),
            ("valid:cech_f2_decision", cech_f2_decision),
            ("valid:underdetermination_k_adm", underdetermination_k_adm),
            ("valid:arc_cover_counts", arc_cover_counts),
            ("valid:maximal_cover_families", maximal_cover_families),
            ("valid:mermin_matrices", mermin_matrices),
            ("valid:gcd_obstruction", gcd_obstruction)]


def _refusal_cases():
    e35 = isotropic(Fraction(3, 5))
    rows, rhs = farkas_rows(e35)
    eta = chsh_farkas(e35)
    gens = [det_column(g) for g in range(16)]
    pr = pr_variant(8)
    c8 = [Fraction(1, 8) if g in ONE_VIOLATION else Fraction(0) for g in range(16)]
    quarter = isotropic(Fraction(3, 4))
    b = [Fraction(1, 16) if g in ONE_VIOLATION else Fraction(0) for g in range(16)]
    off = [Fraction(0) if x > 0 else Fraction(1) for x in pr]

    def signalling():
        p = [Fraction(1, 4)] * 16
        p[0], p[1], p[2], p[3] = Fraction(1, 2), Fraction(1, 2), 0, 0
        construct_extension(p)

    def wrong_mass():
        construct_extension([Fraction(1, 3)] * 16)

    def float_cell():
        construct_extension([0.25] * 16)

    def forged_extension():
        verify_extension([Fraction(1, 4)] * 16, [1] + [0] * 15)

    def mismatched_glue():
        conditional_glue([[1, 0], [0, 0], [0, 0], [0, 0]], [[0, 0], [1, 0], [0, 0], [0, 0]])

    def separator_outside():
        split_triple([Fraction(1, 4)] * 16, 0, Fraction(3, 4))

    def zero_multipliers():
        verify_farkas(rows, rhs, [0] * len(eta))

    def negative_multiplier():
        bad = list(eta)
        bad[0] = Fraction(-1)
        verify_farkas(rows, rhs, bad)

    def farkas_on_local_box():
        h = isotropic(Fraction(1, 2))
        r2, b2 = farkas_rows(h)
        verify_farkas(r2, b2, chsh_farkas(h))

    def l1_dual_outside_box():
        verify_l1_receipt(gens, pr, c8, [2 * y for y in PR_SIGN], -4, 2)

    def l1_dual_above_generator():
        verify_l1_receipt(gens, pr, c8, PR_SIGN, -1, 2)

    def l1_wrong_defect():
        verify_l1_receipt(gens, pr, c8, PR_SIGN, -2, 1)

    def ncf_dual_not_covering():
        bad = list(off)
        bad[1] = Fraction(0)
        verify_ncf_receipt(quarter, b, bad, Fraction(1, 2))

    def ncf_value_overclaimed():
        verify_ncf_receipt(quarter, [2 * x for x in b], off, Fraction(1))

    def cech_not_degree_two():
        bad = [list(c) for c in MP_CTXS]
        bad[0] = [0, 0, 2]
        cech_f2(9, bad, [0] * 6)

    def cech_nonbinary_target():
        cech_f2(9, MP_CTXS, [0, 0, 0, 0, 0, 2])

    def rank_nonbinary():
        f2_rank([[2]], 1)

    return [("refusal:signalling_pair_data", signalling), ("refusal:wrong_context_mass", wrong_mass),
            ("refusal:float_cell", float_cell), ("refusal:forged_extension", forged_extension),
            ("refusal:mismatched_separator_glue", mismatched_glue),
            ("refusal:separator_outside_interval", separator_outside),
            ("refusal:zero_farkas_multipliers", zero_multipliers),
            ("refusal:negative_farkas_multiplier", negative_multiplier),
            ("refusal:farkas_on_local_box", farkas_on_local_box),
            ("refusal:l1_dual_outside_box", l1_dual_outside_box),
            ("refusal:l1_dual_above_generator", l1_dual_above_generator),
            ("refusal:l1_wrong_defect", l1_wrong_defect),
            ("refusal:ncf_dual_not_covering", ncf_dual_not_covering),
            ("refusal:ncf_value_overclaimed", ncf_value_overclaimed),
            ("refusal:cech_not_degree_two", cech_not_degree_two),
            ("refusal:cech_nonbinary_target", cech_nonbinary_target),
            ("refusal:f2_rank_nonbinary", rank_nonbinary)]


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
