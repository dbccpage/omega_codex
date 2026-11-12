#!/usr/bin/env python3
"""Exact CPTP channel and density kernel over Q(i): weighted Kraus families, Choi matrices,
Hermitian LDL* and congruence PSD decisions with negative witnesses, Stinespring dilations,
instruments, densities and their fixtures. Every figure is FINITE_COMPUTATION over int and
fractions.Fraction (Gaussian rationals as pairs); no float is accepted.

Sources (read-only references at pinned revisions; the statements are reconstructed, no
legacy module is imported or copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_quantum_physics/src/exact_channel.rs (weighted Kraus admission, the
  1/10^30 defect, Choi index i * d_out + r, LDL* Choi-to-Kraus factorization, Stinespring
  with rational-square weights, the dp8 controls); cptp_channels_stinespring.rs (weighted
  dilation V*(I (x) G)V = I); exact_instrument.rs (outcome-selected dilation);
  exact_hermitian.rs (decide_psd, the diag(0,2,-1) trap); density_matrix.rs (exact
  densities, purity = populations + coherence weight); qddc.rs (the retraction channel);
  bell_state.rs (Werner and isotropic families); ancilla_capacity.rs;
  code/rust/core_linear_algebra/src/exact_field/ordered.rs (LDL* stopping witnesses) and
  congruence.rs (S* A S = D with the shear c = M_ij^-1);
  code/rust/tests/core_quantum_physics/states_channels_exact_tests.rs,
  qddc.rs, ancilla_capacity.rs, channels/completely_positive_import_boundary.rs.
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  code/python/src/linear_algebra/entropy_dichotomy.py and
  code/rust/src/linear_algebra/entropy_dichotomy.rs (validate_psd);
  code/python/src/qm/born_effect_valuation.py and born_hermitian_valuation.py
  (gram_decomposition with lifted negative witnesses);
  code/rust/src/qm/campaigns/channel_census.rs (Kraus ranks, conductors, a/b = ab (1/b)^2);
  dag/derivations/12_finite_qm_structure/sources/qm_ancilla_capacity.md (AC1-AC5).

Kernel and re-checker. Builders: hermitian_ldl, congruence, kraus_from_choi, stinespring,
weighted_stinespring, square_split, ancilla attainer. Independent re-checkers that never
call a builder: verify_psd_cert (L D L* = A, D >= 0, L unit lower), verify_negative
(v* A v = value < 0 recomputed from A), verify_congruence (an independent determinant
det S = +-1, S* A S = diag(D)), verify_kraus_tp (weights >= 0, exact d_out x d_in shapes,
sum w K* K = I), verify_kraus_choi (the same, and Choi equality), verify_isometry
(positive environment metric), verify_split (exact rational coefficients). Every
re-checker validates its own inputs. Every certificate a case uses is re-verified, and forged certificates are
refused.

Not computed: real-valued (irrational) data; Sylvester's law and the general Choi theorem
as statements (only replayed instances); minimality of the Stinespring dimension over C
(the kernel computes rank J and the LDL* family of that size, it does not search smaller
families); the Z6^2 projective-twist ancillas of the PFP test (the I_6/6 table is computed
from declared block sizes); trace norms of non-diagonal differences (T27).

Usage: python3 scripts/check_exact_channel_kernel.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from math import isqrt
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_spec = importlib.util.spec_from_file_location(
    "_local_tomography_check", ROOT / "scripts" / "check_local_tomography.py")
_lt = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_lt)
G, gq, Refusal = _lt.G, _lt.gq, _lt.Refusal
mmul, adj, kron, madd, ident = _lt.mmul, _lt.adj, _lt.kron, _lt.madd, _lt.ident
rank_exact = _lt._cb.rank_exact
F = Fraction
I = G(0, 1)
TINY = F(1, 10 ** 30)


def _expect(cond, msg):
    """Explicit check that stays active under python -O."""
    if not cond:
        raise AssertionError(msg)


def _rat(x, name="value"):
    return _lt._exact(x, name)


# ---------------------------------------------------------------- matrices over Q(i)
def mat(rows, name="matrix"):
    """Validated matrix over Q(i); entries int, Fraction or G (floats and bools refused)."""
    return _lt.gmat(rows)


def shape(a):
    return len(a), len(a[0])


def zeros(r, c):
    return [[G() for _ in range(c)] for _ in range(r)]


def scale(c, a):
    return _lt.scale(c, a)


def msub(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def trace(a):
    return _lt.trace(a)


def diag(vals):
    n = len(vals)
    return [[gq(vals[i]) if i == j else G() for j in range(n)] for i in range(n)]


def ginv(z):
    z = gq(z)
    n = z.norm_sq()
    if n == 0:
        raise Refusal("division by zero in Q(i)")
    return G(z.re / n, -z.im / n)


def unit(n, i, j):
    m = zeros(n, n)
    m[i][j] = G(1)
    return m


def require_square(a, name="matrix"):
    r, c = shape(a)
    if r != c:
        raise Refusal(f"{name}: {r}x{c} is not square")
    return r


def require_hermitian(a, name="matrix"):
    n = require_square(a, name)
    for i in range(n):
        for j in range(i, n):
            if a[i][j] != a[j][i].conj():
                raise Refusal(f"{name}: not Hermitian at ({i}, {j})")
    return n


def hform(a, v):
    v = [gq(x) for x in v]
    if len(v) != len(a):
        raise Refusal("vector length does not match the matrix")
    return sum((v[i].conj() * a[i][j] * v[j] for i in range(len(v)) for j in range(len(v))), G())


def realify(a):
    n, m = shape(a)
    return ([[a[i][j].re for j in range(m)] + [-a[i][j].im for j in range(m)] for i in range(n)] +
            [[a[i][j].im for j in range(m)] + [a[i][j].re for j in range(m)] for i in range(n)])


def grank(a):
    """Rank over Q(i): the realification has rank 2 rank_C (check_cycle_balance_phi1.rank_exact)."""
    r = rank_exact(realify(a))
    _expect(r % 2 == 0, "realified rank is odd")
    return r // 2


def gdet(a):
    """Determinant over Q(i) by elimination; used only by the re-checkers."""
    n = require_square(a)
    m = [row[:] for row in a]
    det = G(1)
    for c in range(n):
        p = next((r for r in range(c, n) if m[r][c] != G()), None)
        if p is None:
            return G()
        if p != c:
            m[c], m[p] = m[p], m[c]
            det = -det
        det = det * m[c][c]
        inv = ginv(m[c][c])
        for r in range(c + 1, n):
            f = m[r][c] * inv
            if f != G():
                m[r] = [x - f * y for x, y in zip(m[r], m[c])]
    return det


def is_rational_matrix(a):
    return all(x.im == 0 for r in a for x in r)


# ---------------------------------------------------------------- PSD: LDL* (builder)
def _solve_lower_adjoint(L, w):
    n = len(L)
    v = [G() for _ in range(n)]
    for i in range(n - 1, -1, -1):
        acc = gq(w[i])
        for m in range(i + 1, n):
            acc = acc - L[m][i].conj() * v[m]
        v[i] = acc
    return v


def hermitian_ldl(a):
    """LDL* without pivoting (ordered.rs). Returns ('psd', L, D) or
    ('negative', {'step', 'kind', 'vector', 'value'}); 'step' is the 0-based pivot index
    (index 1 is the second pivot). Over an ordered field with positive
    norms this is a complete decision: a PSD Schur complement with a zero diagonal entry has
    a zero row, so no pivoting is needed."""
    a = mat(a)
    n = require_hermitian(a)
    L = ident(n)
    D = [F(0)] * n

    def coupling(i, j):
        return sum((L[i][k] * D[k] * L[j][k].conj() for k in range(j)), G())

    for j in range(n):
        piv = a[j][j] - coupling(j, j)
        _expect(piv.im == 0, "Hermitian pivot not real")
        D[j] = piv.re
        if piv.re < 0:
            w = [G(int(i == j)) for i in range(n)]
            return "negative", {"step": j, "kind": "negative_pivot",
                                "vector": _solve_lower_adjoint(L, w), "value": piv.re}
        if piv.re == 0:
            for i in range(j + 1, n):
                s_ij = a[i][j] - coupling(i, j)
                if s_ij != G():
                    s_ii = a[i][i] - coupling(i, i)
                    x = -(s_ii + G(1)) * ginv(G(2) * s_ij)
                    w = [G() for _ in range(n)]
                    w[j], w[i] = x, G(1)
                    return "negative", {"step": j, "kind": "zero_pivot_nonzero_column",
                                        "row": i, "vector": _solve_lower_adjoint(L, w),
                                        "value": F(-1)}
            continue
        inv = ginv(piv)
        for i in range(j + 1, n):
            L[i][j] = (a[i][j] - coupling(i, j)) * inv
    return "psd", L, D


def psd_decision(a):
    """{'psd': True, 'L', 'D'} or {'psd': False, 'vector', 'value'}, re-verified."""
    a = mat(a)
    out = hermitian_ldl(a)
    if out[0] == "psd":
        verify_psd_cert(a, out[1], out[2])
        return {"psd": True, "L": out[1], "D": out[2]}
    verify_negative(a, out[1]["vector"], out[1]["value"])
    return dict(out[1], psd=False)


# ---------------------------------------------------------------- PSD: re-checkers
def verify_psd_cert(a, L, D):
    """L unit lower triangular, every D_k >= 0 rational, L diag(D) L* == A."""
    a, L = mat(a), mat(L)
    n = require_hermitian(a)
    if shape(L) != (n, n) or not isinstance(D, list) or len(D) != n:
        raise Refusal("PSD certificate: wrong shape")
    for i in range(n):
        for j in range(i, n):
            if L[i][j] != G(int(i == j)):
                raise Refusal("PSD certificate: L is not unit lower triangular")
    for d in D:
        if _rat(d, "pivot") < 0:
            raise Refusal("PSD certificate: negative pivot")
    if mmul(mmul(L, diag(D)), adj(L)) != a:
        raise Refusal("PSD certificate: L D L* differs from the matrix")
    return True


def verify_negative(a, v, value):
    """v* A v recomputed from A must equal the claimed value, and the value is negative."""
    a = mat(a)
    require_hermitian(a)
    value = _rat(value, "witness value")
    if value >= 0:
        raise Refusal("negative witness: claimed value is not negative")
    if hform(a, v) != G(value):
        raise Refusal("negative witness: v* A v differs from the claimed value")
    return True


# ---------------------------------------------------------------- PSD: congruence (builder)
def congruence(a):
    """S* A S = diag(D) with S invertible (congruence.rs): symmetric swap, the shear
    c = M_ij^-1 when the trailing diagonal is zero, and elimination."""
    a = mat(a)
    n = require_hermitian(a)
    M = [r[:] for r in a]
    S = ident(n)

    def swap(k, i):
        M[k], M[i] = M[i], M[k]
        for r in M:
            r[k], r[i] = r[i], r[k]
        for r in S:
            r[k], r[i] = r[i], r[k]

    def add_multiple(target, source, f):
        for r in range(n):
            M[r][target] = M[r][target] + f * M[r][source]
            S[r][target] = S[r][target] + f * S[r][source]
        fc = f.conj()
        M[target] = [x + fc * y for x, y in zip(M[target], M[source])]

    D = []
    for k in range(n):
        if M[k][k] == G():
            i = next((i for i in range(k + 1, n) if M[i][i] != G()), None)
            if i is not None:
                swap(k, i)
            else:
                ij = next(((i, j) for i in range(k, n) for j in range(i + 1, n)
                           if M[i][j] != G()), None)
                if ij is None:
                    D.extend([F(0)] * (n - k))
                    break
                i, j = ij
                add_multiple(i, j, ginv(M[i][j]))
                swap(k, i)
        piv = M[k][k]
        _expect(piv.im == 0, "congruence pivot not real")
        D.append(piv.re)
        inv = ginv(piv)
        for l in range(k + 1, n):
            mu = M[k][l] * inv
            if mu != G():
                add_multiple(l, k, -mu)
    return S, D


def verify_congruence(a, S, D):
    """Re-checker: S square of the right size with det S = +-1 (independent determinant;
    the builder uses only swaps and shears), and S* A S == diag(D) entry for entry."""
    a, S = mat(a), mat(S)
    n = require_hermitian(a)
    if shape(S) != (n, n) or not isinstance(D, list) or len(D) != n:
        raise Refusal("congruence certificate: wrong shape")
    det = gdet(S)
    if det == G():
        raise Refusal("congruence certificate: the transform is singular")
    if det not in (G(1), G(-1)):
        raise Refusal("congruence certificate: det S is not +-1")
    if mmul(mmul(adj(S), a), S) != diag([_rat(d, "diagonal") for d in D]):
        raise Refusal("congruence certificate: S* A S differs from the claimed diagonal")
    return True


def inertia(a):
    S, D = congruence(a)
    verify_congruence(a, S, D)
    return (sum(d > 0 for d in D), sum(d < 0 for d in D), sum(d == 0 for d in D)), S, D


def decide_psd(a):
    """Congruence decision (exact_hermitian.rs): PSD with diag(D) >= 0, or the column
    S e_j at a negative D_j, whose form value is recomputed from A and must equal D_j."""
    S, D = congruence(a)
    verify_congruence(a, S, D)
    for j, d in enumerate(D):
        if d < 0:
            v = [S[i][j] for i in range(len(S))]
            verify_negative(a, v, d)
            return {"psd": False, "vector": v, "value": d}
    return {"psd": True, "D": D}


# ---------------------------------------------------------------- Kraus channels
def _dim(x, name):
    if isinstance(x, bool) or not isinstance(x, int) or x < 1:
        raise Refusal(f"{name}: positive integer dimension required")
    return x


def _checked_terms(d_in, d_out, terms):
    """Each weight exact and >= 0, each operator an exact d_out x d_in matrix."""
    d_in, d_out = _dim(d_in, "d_in"), _dim(d_out, "d_out")
    if not isinstance(terms, list) or not terms:
        raise Refusal("a Kraus family needs at least one operator")
    clean = []
    for idx, term in enumerate(terms):
        if not isinstance(term, tuple) or len(term) != 2:
            raise Refusal(f"term {idx} is not a (weight, operator) pair")
        w, k = _rat(term[0], f"weight {idx}"), mat(term[1])
        if w < 0:
            raise Refusal(f"weight {idx} is negative")
        if shape(k) != (d_out, d_in):
            raise Refusal(f"Kraus operator {idx} is {shape(k)}, expected {(d_out, d_in)}")
        clean.append((w, k))
    return clean


def verify_kraus_tp(d_in, d_out, terms):
    """Re-checker: weights >= 0, exact shapes, sum_k w_k K_k* K_k = I entry for entry."""
    terms = _checked_terms(d_in, d_out, terms)
    total = zeros(d_in, d_in)
    for w, k in terms:
        total = madd(total, scale(w, mmul(adj(k), k)))
    target = ident(d_in)
    for r in range(d_in):
        for c in range(d_in):
            if total[r][c] != target[r][c]:
                raise Refusal(f"not trace preserving at ({r}, {c})")
    return True


def admit_kraus(d_in, d_out, terms, label=""):
    """Accept sum_k w_k K_k rho K_k* only when w_k >= 0, every K_k is d_out x d_in and
    sum_k w_k K_k* K_k = I exactly."""
    clean = _checked_terms(d_in, d_out, list(terms))
    verify_kraus_tp(d_in, d_out, clean)
    return {"d_in": d_in, "d_out": d_out, "terms": clean, "label": label}


def unit_kraus(d_in, d_out, ops, label=""):
    return admit_kraus(d_in, d_out, [(1, k) for k in ops], label)


def _state(rho, d):
    rho = mat(rho)
    if shape(rho) != (d, d):
        raise Refusal(f"operator is {shape(rho)}, expected {(d, d)}")
    return rho


def apply(ch, rho):
    rho = _state(rho, ch["d_in"])
    out = zeros(ch["d_out"], ch["d_out"])
    for w, k in ch["terms"]:
        out = madd(out, scale(w, mmul(mmul(k, rho), adj(k))))
    return out


def adjoint_apply(ch, e):
    e = _state(e, ch["d_out"])
    out = zeros(ch["d_in"], ch["d_in"])
    for w, k in ch["terms"]:
        out = madd(out, scale(w, mmul(mmul(adj(k), e), k)))
    return out


def compose(first, then):
    """`then` after `first`."""
    if first["d_out"] != then["d_in"]:
        raise Refusal("cannot compose: output dimension does not match input dimension")
    return admit_kraus(first["d_in"], then["d_out"],
                       [(wn * ws, mmul(kn, ks)) for wn, kn in then["terms"]
                        for ws, ks in first["terms"]], then["label"] + "o" + first["label"])


def vec(k, d_in, d_out):
    return [k[r][i] for i in range(d_in) for r in range(d_out)]


def outer(u, v):
    return [[x * y.conj() for y in v] for x in u]


def choi(ch):
    """J = sum_k w_k vec(K_k) vec(K_k)*, vec(K)[i * d_out + r] = K[r][i]."""
    n = ch["d_in"] * ch["d_out"]
    j = zeros(n, n)
    for w, k in ch["terms"]:
        v = vec(k, ch["d_in"], ch["d_out"])
        j = madd(j, scale(w, outer(v, v)))
    return j


def apply_choi(J, d_in, d_out, rho):
    J = mat(J)
    if shape(J) != (d_in * d_out, d_in * d_out):
        raise Refusal("Choi matrix has the wrong shape")
    rho = _state(rho, d_in)
    return [[sum((rho[i][j] * J[i * d_out + r][j * d_out + s]
                  for i in range(d_in) for j in range(d_in)), G())
             for s in range(d_out)] for r in range(d_out)]


def partial_trace_out(J, d_in, d_out):
    return [[sum((J[i * d_out + r][j * d_out + r] for r in range(d_out)), G())
             for j in range(d_in)] for i in range(d_in)]


def choi_report(J, d_in, d_out):
    """Hermitian, PSD (LDL*, re-verified) and Tr_out J = I, without refusing."""
    J = mat(J)
    if shape(J) != (d_in * d_out, d_in * d_out):
        raise Refusal("Choi matrix has the wrong shape")
    require_hermitian(J, "Choi matrix")
    return {"psd": psd_decision(J), "tp": partial_trace_out(J, d_in, d_out) == ident(d_in)}


def admit_choi(J, d_in, d_out):
    """Accept J only when it is (d_in d_out)^2, Hermitian, PSD and Tr_out J = I."""
    rep = choi_report(J, d_in, d_out)
    if not rep["psd"]["psd"]:
        raise Refusal("the Choi matrix is not positive semidefinite (not completely positive)")
    if not rep["tp"]:
        raise Refusal("Tr_out J is not the identity (not trace preserving)")
    return rep


def verify_kraus_choi(J, d_in, d_out, terms):
    """Re-checker: the family is complete and its Choi matrix is J."""
    J = mat(J)
    terms = _checked_terms(d_in, d_out, terms)
    verify_kraus_tp(d_in, d_out, terms)
    n = d_in * d_out
    if shape(J) != (n, n):
        raise Refusal("Choi matrix has the wrong shape")
    acc = zeros(n, n)
    for w, k in terms:
        v = vec(k, d_in, d_out)
        acc = madd(acc, scale(w, outer(v, v)))
    if acc != J:
        raise Refusal("the Kraus family does not reproduce the Choi matrix")
    return True


def kraus_from_choi(J, d_in, d_out):
    """Constructive Choi step: LDL* pivots become weights and columns of L become Kraus
    operators (op[r][i] = L[i d_out + r][k]); replayed (Choi equality, count = rank J)."""
    admit_choi(J, d_in, d_out)
    tag, L, D = hermitian_ldl(J)
    _expect(tag == "psd", "admitted Choi matrix not PSD")
    terms = [(D[k], [[L[i * d_out + r][k] for i in range(d_in)] for r in range(d_out)])
             for k in range(len(D)) if D[k] != 0]
    ch = admit_kraus(d_in, d_out, terms, "Choi factorization")
    verify_kraus_choi(J, d_in, d_out, ch["terms"])
    if len(terms) != grank(J):
        raise Refusal("factorization size differs from rank J")
    return ch


def same_channel(a, b):
    return a["d_in"] == b["d_in"] and a["d_out"] == b["d_out"] and choi(a) == choi(b)


def kraus_rank(ch):
    return grank(choi(ch))


# ---------------------------------------------------------------- dilations and splits
def rational_sqrt(q):
    q = _rat(q)
    if q < 0:
        return None
    a, b = isqrt(q.numerator), isqrt(q.denominator)
    return F(a, b) if a * a == q.numerator and b * b == q.denominator else None


def stinespring(ch):
    """V = sum_k sqrt(w_k) K_k (x) |k>, row (o, k) -> o r + k; refused when a weight is
    not a rational square (this does not exclude a larger family over Q(i))."""
    r = len(ch["terms"])
    V = zeros(ch["d_out"] * r, ch["d_in"])
    for k, (w, op) in enumerate(ch["terms"]):
        root = rational_sqrt(w)
        if root is None:
            raise Refusal(f"weight {k} = {w} is not the square of a rational")
        for o in range(ch["d_out"]):
            for i in range(ch["d_in"]):
                V[o * r + k][i] = op[o][i] * root
    return V


def verify_isometry(V, metric=None):
    """V* (I (x) G) V = I, G = diag(metric) with every entry > 0 on the environment (plain
    isometry: G = I)."""
    V = mat(V)
    rows, cols = shape(V)
    if metric is None:
        W = V
    else:
        metric = [_rat(x, "metric") for x in metric]
        r = len(metric)
        if r == 0 or rows % r != 0:
            raise Refusal("environment metric length does not divide the row count")
        if any(x <= 0 for x in metric):
            raise Refusal("environment metric entries must be positive")
        W = [[V[a][b] * metric[a % r] for b in range(cols)] for a in range(rows)]
    if mmul(adj(V), W) != ident(cols):
        raise Refusal("not an isometry for the declared environment metric")
    return True


def dilation_apply(V, d_out, r, rho, metric=None):
    """Tr_env (V rho V*), weighted by metric when given."""
    big = mmul(mmul(V, mat(rho)), adj(V))
    m = metric or [1] * r
    return [[sum((big[o * r + k][p * r + k] * m[k] for k in range(r)), G())
             for p in range(d_out)] for o in range(d_out)]


def complementary(V, d_out, r, rho):
    big = mmul(mmul(V, mat(rho)), adj(V))
    return [[sum((big[o * r + k][o * r + l] for o in range(d_out)), G())
             for l in range(r)] for k in range(r)]


def weighted_stinespring(ch):
    """From the minimal (LDL*) Kraus family: V = sum_k K_k (x) |k>, metric G = diag(w_k)."""
    mn = kraus_from_choi(choi(ch), ch["d_in"], ch["d_out"])
    r = len(mn["terms"])
    V = zeros(ch["d_out"] * r, ch["d_in"])
    for k, (_w, op) in enumerate(mn["terms"]):
        for o in range(ch["d_out"]):
            for i in range(ch["d_in"]):
                V[o * r + k][i] = op[o][i]
    metric = [w for w, _ in mn["terms"]]
    verify_isometry(V, metric)
    return V, metric, mn


def four_squares(n, budget):
    """Nonnegative integers (at most four) with squares summing to n; bounded search."""
    if isinstance(n, bool) or not isinstance(n, int) or n < 0:
        raise Refusal("nonnegative integer required")
    steps = [0]

    def search(m, k, cap):
        if m == 0:
            return []
        if k == 0:
            return None
        for a in range(min(isqrt(m), cap), 0, -1):
            steps[0] += 1
            if steps[0] > budget:
                raise Refusal("four-square search budget exhausted")
            if a * a * k < m:
                return None
            rest = search(m - a * a, k - 1, a)
            if rest is not None:
                return [a] + rest
        return None

    out = search(n, 4, isqrt(n))
    _expect(out is not None, "Lagrange four-square theorem violated")
    return out


def square_split(w, budget):
    """w = a/b = (ab)/b^2: coefficients x_i / b with sum (x_i / b)^2 = w."""
    w = _rat(w, "weight")
    if w < 0:
        raise Refusal("negative weight")
    xs = four_squares(w.numerator * w.denominator, budget)
    return [F(x, w.denominator) for x in xs]


def verify_split(w, coeffs):
    """Re-checker: exact rational coefficients (no float, no complex entry), sum c^2 = w."""
    w = _rat(w, "weight")
    if not isinstance(coeffs, list) or not coeffs:
        raise Refusal("square split needs a nonempty coefficient list")
    coeffs = [_rat(c, "split coefficient") for c in coeffs]
    if sum(c * c for c in coeffs) != w:
        raise Refusal("square split does not sum to the weight")
    return True


def redundant_split(a, b):
    """a/b = (ab) (1/b)^2: ab copies of K/b (channel_census.rs rational_kraus_weight)."""
    if b <= 0 or a < 0 or a > b:
        raise Refusal("probability a/b with 0 <= a <= b required")
    return a * b, F(1, b)


def to_unit_weight(ch, budget):
    ops = []
    for w, k in ch["terms"]:
        cs = square_split(w, budget)
        verify_split(w, cs)
        ops.extend(scale(c, k) for c in cs)
    unit = unit_kraus(ch["d_in"], ch["d_out"], ops, ch["label"])
    if not same_channel(unit, ch):
        raise Refusal("unit-weight family changed the channel")
    return unit


# ---------------------------------------------------------------- instruments
def admit_instrument(d_in, d_out, groups):
    if not groups:
        raise Refusal("an instrument needs at least one outcome")
    ops, ranges = [], []
    for g in groups:
        ranges.append((len(ops), len(ops) + len(g)))
        ops.extend(g)
    return {"channel": unit_kraus(d_in, d_out, ops, "instrument"), "ranges": ranges}


def outcome_ops(inst, o):
    if not 0 <= o < len(inst["ranges"]):
        raise Refusal(f"outcome {o} out of range")
    a, b = inst["ranges"][o]
    return [k for _, k in inst["channel"]["terms"][a:b]]


def effect(inst, o):
    d = inst["channel"]["d_in"]
    return sum_mats([mmul(adj(k), k) for k in outcome_ops(inst, o)], d)


def sum_mats(ms, d):
    out = zeros(d, d)
    for m in ms:
        out = madd(out, m)
    return out


def outcome_map(inst, o, rho):
    d = inst["channel"]["d_out"]
    return sum_mats([mmul(mmul(k, rho), adj(k)) for k in outcome_ops(inst, o)], d)


def dilation_outcome_map(inst, o, rho):
    """Project the environment of V = sum K_oa (x) |o,a> onto outcome o, then trace it."""
    ch = inst["channel"]
    V = stinespring(ch)
    r = len(ch["terms"])
    a, b = inst["ranges"][o]
    sel = [[V[row][c] if a <= row % r < b else G() for c in range(len(V[0]))]
           for row in range(len(V))]
    return dilation_apply(sel, ch["d_out"], r, rho)


# ---------------------------------------------------------------- densities
def admit_density(rho):
    rho = mat(rho)
    require_hermitian(rho, "density")
    if not psd_decision(rho)["psd"]:
        raise Refusal("density is not positive semidefinite")
    if trace(rho) != G(1):
        raise Refusal("density does not have trace one")
    return rho


def ptrace_second(m, d1, d2):
    if shape(m) != (d1 * d2, d1 * d2):
        raise Refusal("bipartite shape mismatch")
    return [[sum((m[a * d2 + k][b * d2 + k] for k in range(d2)), G()) for b in range(d1)]
            for a in range(d1)]


def ptrace_first(m, d1, d2):
    if shape(m) != (d1 * d2, d1 * d2):
        raise Refusal("bipartite shape mismatch")
    return [[sum((m[k * d2 + a][k * d2 + b] for k in range(d1)), G()) for b in range(d2)]
            for a in range(d2)]


def ptranspose_second(m, d1, d2):
    if shape(m) != (d1 * d2, d1 * d2):
        raise Refusal("bipartite shape mismatch")
    return [[m[(r // d2) * d2 + c % d2][(c // d2) * d2 + r % d2] for c in range(d1 * d2)]
            for r in range(d1 * d2)]


def mixture(parts):
    if not parts:
        raise Refusal("empty mixture")
    tot, acc = F(0), None
    for w, rho in parts:
        w = _rat(w)
        if w < 0:
            raise Refusal("negative mixture weight")
        tot += w
        acc = scale(w, rho) if acc is None else madd(acc, scale(w, rho))
    if tot != 1:
        raise Refusal("mixture weights do not sum to one")
    return admit_density(acc)


def purity(rho):
    return sum((x.norm_sq() for r in rho for x in r), F(0))


def coherence_weight(rho):
    return sum((rho[i][j].norm_sq() for i in range(len(rho)) for j in range(len(rho)) if i != j),
               F(0))


def populations(rho):
    return [rho[i][i].re for i in range(len(rho))]


def trace_distance_diagonal(a, b):
    """1/2 ||A - B||_1 for commuting diagonal operators only (T27 carries the general case)."""
    x = msub(mat(a), mat(b))
    if any(x[i][j] != G() for i in range(len(x)) for j in range(len(x)) if i != j):
        raise Refusal("difference is not diagonal; trace-norm certificate needed")
    return sum((abs(x[i][i].re) for i in range(len(x))), F(0)) / 2


def verify_spectrum(h, declared):
    """Distinct rationals: prod (H - l_i) = 0 and every Lagrange projector is nonzero.
    Returns {l: multiplicity}."""
    n = require_hermitian(h)
    ls = [_rat(x) for x in declared]
    if len(set(ls)) != len(ls) or not ls:
        raise Refusal("declared spectrum must be nonempty and distinct")
    prod = ident(n)
    for l in ls:
        prod = mmul(prod, msub(h, scale(l, ident(n))))
    if prod != zeros(n, n):
        raise Refusal("declared spectrum misses an eigenvalue")
    mult = {}
    for j, lj in enumerate(ls):
        P = ident(n)
        for i, li in enumerate(ls):
            if i != j:
                P = scale(F(1) / (lj - li), mmul(P, msub(h, scale(li, ident(n)))))
        if P == zeros(n, n):
            raise Refusal(f"{lj} is not an eigenvalue")
        mult[lj] = trace(P).re
    return mult


# ---------------------------------------------------------------- channel families
PX = [[0, 1], [1, 0]]
PY = [[0, G(0, -1)], [I, 0]]
PZ = [[1, 0], [0, -1]]


def depolarizing_qubit(p):
    p = _rat(p)
    if not 0 <= p <= 1:
        raise Refusal("p out of range")
    q = p / 4
    return admit_kraus(2, 2, [(1 - 3 * q, ident(2)), (q, PX), (q, PY), (q, PZ)], "dep")


def depolarizing(d, p):
    """(1 - p) rho + p tr(rho) I / d by matrix units of weight p / d."""
    p = _rat(p)
    if not 0 <= p <= 1:
        raise Refusal("p out of range")
    return admit_kraus(d, d, [(1 - p, ident(d))] +
                       [(p / d, unit(d, r, c)) for r in range(d) for c in range(d)], "depd")


def gad(s, g):
    """Generalized amplitude damping, survival amplitude s, bath ground population g,
    gamma = 1 - s^2: weights (g, diag(1,s)), (g gamma, |0><1|), (1-g, diag(s,1)),
    ((1-g) gamma, |1><0|)."""
    s, g = _rat(s), _rat(g)
    if not (0 <= s <= 1 and 0 <= g <= 1):
        raise Refusal("parameter out of range")
    gm = 1 - s * s
    return admit_kraus(2, 2, [(g, diag([1, s])), (g * gm, unit(2, 0, 1)),
                              (1 - g, diag([s, 1])), ((1 - g) * gm, unit(2, 1, 0))], "gad")


def entanglement_fidelity(J, d):
    return sum((J[i * d + i][j * d + j] for i in range(d) for j in range(d)), G()).re / (d * d)


def retraction(P):
    """R(rho) = P rho P + tr((I-P) rho) P / r: Kraus {P (1)} u {P E_ij (I-P) (1/r)}."""
    P = mat(P)
    n = require_hermitian(P, "projector")
    if mmul(P, P) != P or P == zeros(n, n):
        raise Refusal("a nonzero orthogonal projector is required")
    r = trace(P).re
    Q = msub(ident(n), P)
    terms = [(1, P)] + [(1 / r, mmul(mmul(P, unit(n, i, j)), Q))
                        for i in range(n) for j in range(n)]
    return admit_kraus(n, n, terms, "retraction"), P, Q, r


def retraction_step(ch, rho, eta):
    eta = _rat(eta)
    if not 0 <= eta <= 1:
        raise Refusal("step size out of [0, 1]")
    return admit_density(madd(scale(1 - eta, rho), scale(eta, apply(ch, rho))))


def bell(kind):
    v = {"phi+": [1, 0, 0, 1], "psi-": [0, 1, -1, 0]}[kind]
    return scale(F(1, 2), outer([gq(x) for x in v], [gq(x) for x in v]))


def werner(p):
    """p |Psi-><Psi-| + (1-p) I/4 (bell_state.rs uses the singlet)."""
    p = _rat(p)
    if not 0 <= p <= 1:
        raise Refusal("p out of range")
    return mixture([(p, bell("psi-")), (1 - p, scale(F(1, 4), ident(4)))])


def isotropic(f, d):
    f = _rat(f)
    if not 0 <= f <= 1 or d < 2:
        raise Refusal("isotropic parameter out of range")
    n = d * d
    P = [[G(F(1, d)) if (a % (d + 1) == 0 and b % (d + 1) == 0) else G() for b in range(n)]
         for a in range(n)]
    return admit_density(madd(scale(f, P), scale((1 - f) / (n - 1), msub(ident(n), P))))


def is_ppt(rho, d1, d2):
    return psd_decision(ptranspose_second(rho, d1, d2))["psd"]


def concurrence_spin_flip_invariant(rho, declared):
    """Two qubits with rho~ = (Y (x) Y) conj(rho) (Y (x) Y) equal to rho: the square roots
    of the eigenvalues of rho rho~ = rho^2 are the eigenvalues of rho (rho >= 0), so
    C = max(0, 2 lambda_max - 1), with the spectrum verified exactly."""
    yy = kron(mat(PY), mat(PY))
    flipped = mmul(mmul(yy, [[x.conj() for x in r] for r in rho]), yy)
    if flipped != rho:
        raise Refusal("rho is not spin-flip invariant")
    spec = verify_spectrum(rho, declared)
    if sum(m for m in spec.values()) != 4:
        raise Refusal("declared spectrum incomplete")
    return max(F(0), 2 * max(spec) - 1)


# ---------------------------------------------------------------- ancilla capacity (AC1-AC5)
def ancilla_capacity(sectors, blocks):
    """sectors: [(weight p_s, normalized spectrum)]; blocks: ancilla simple-block sizes."""
    if not blocks or any(isinstance(b, bool) or not isinstance(b, int) or b < 1 for b in blocks):
        raise Refusal("ancilla blocks must be positive integers")
    if not sectors:
        raise Refusal("system must have at least one sector")
    ws = [_rat(p) for p, _ in sectors]
    if any(w < 0 for w in ws) or sum(ws) != 1:
        raise Refusal("sector weights must be nonnegative and sum to one")
    m = max(blocks)
    pur, rank, w, sep, lam_max = F(0), 0, F(0), F(0), F(0)
    for p, spec in sectors:
        spec = [_rat(x) for x in spec]
        if any(x < 0 for x in spec) or sum(spec) != 1:
            raise Refusal("sector spectrum must be a probability vector")
        lam = sorted((p * x for x in spec), reverse=True)
        groups = [sum(lam[j:j + m]) for j in range(0, len(lam), m)]
        pur += sum(g * g for g in groups)
        nz = sum(x > 0 for x in lam)
        rank += -(-nz // m)
        w = max(w, groups[0])
        sep += sum(x * x for x in lam)
        lam_max = max([lam_max] + lam)
    return {"m": m, "purity": pur, "rank": rank, "w": w, "distance": 1 - w,
            "separable_purity": sep, "separable_distance": 1 - lam_max}


def ancilla_attainer(spectrum, m):
    """Block purification of diag(spectrum) (decreasing) on C^n (x) C^m over Q: entries
    sqrt(l_i l_k) within a group; refused when one is irrational."""
    lam = [_rat(x) for x in spectrum]
    n = len(lam)
    sigma = zeros(n * m, n * m)
    for j in range(0, n, m):
        grp = list(range(j, min(j + m, n)))
        for a, i in enumerate(grp):
            for b, k in enumerate(grp):
                root = rational_sqrt(lam[i] * lam[k])
                if root is None:
                    raise Refusal("irrational attainer coefficient")
                sigma[i * m + a][k * m + b] = G(root)
    return sigma


# ---------------------------------------------------------------- the H/3 channel
H3 = [[1, G(1, 1)], [G(1, -1), -1]]


# ---------------------------------------------------------------- cases
def _valid_cases():
    def ldl_witnesses():
        rows = []
        for A, kind, value in (([[1, 2], [2, 1]], "negative_pivot", -3),
                               ([[0, 1], [1, 0]], "zero_pivot_nonzero_column", -1),
                               ([[1, 1, 0], [1, 1, 1], [0, 1, 1]], "zero_pivot_nonzero_column", -1),
                               ([[0, G(0, -1)], [I, 0]], "zero_pivot_nonzero_column", -1)):
            d = psd_decision(mat(A))
            _expect(not d["psd"] and d["kind"] == kind and d["value"] == value, str(d))
            rows.append(d)
        _expect(rows[0]["vector"] == [G(-2), G(1)], "negative-pivot witness not lifted")
        _expect(rows[1]["vector"] == [G(F(-1, 2)), G(1)], str(rows[1]["vector"]))
        _expect(rows[2]["vector"] == [G(1), G(-1), G(1)] and rows[2]["step"] == 1, "prefix")
        _expect(rows[3]["vector"] == [G(0, F(1, 2)), G(1)], "sigma_y witness")
        return "LDL* witnesses: (-2,1) -> -3, (-1/2,1) -> -1, (1,-1,1) -> -1, (i/2,1) -> -1"

    def ldl_psd_and_trap():
        d = psd_decision(mat([[2, G(1, 1)], [G(1, -1), 3]]))
        _expect(d["psd"] and d["D"] == [2, 2] and d["L"][1][0] == G(F(1, 2), F(-1, 2)), str(d))
        d2 = psd_decision(mat([[1, 1], [1, 1]]))
        _expect(d2["psd"] and d2["D"] == [1, 0], str(d2))
        trap = mat([[0, 0, 0], [0, 2, 0], [0, 0, -1]])
        minors = [trap[0][0].re, (trap[0][0] * trap[1][1] - trap[0][1] * trap[1][0]).re,
                  gdet(trap).re]
        _expect(minors == [0, 0, 0] and trace(trap) == G(1), str(minors))
        t1, t2 = psd_decision(trap), decide_psd(trap)
        _expect(not t1["psd"] and not t2["psd"] and t2["value"] == -1, str((t1, t2)))
        _expect(t1["vector"] == [G(), G(), G(1)], str(t1["vector"]))
        return "[[2,1+i],[1-i,3]]: D = (2, 2); diag(0,2,-1): minors 0, 0, 0, witness e3 -> -1"

    def congruence_inertia():
        for n in range(2, 7):
            K = mat([[0 if i == j else 1 for j in range(n)] for i in range(n)])
            inn, S, _D = inertia(K)
            _expect(inn == (1, n - 1, 0) and gdet(S) in (G(1), G(-1)), f"K_{n}: {inn}")
        edges = [(i, (i + 1) % 5) for i in range(5)] + [(5 + i, 5 + (i + 2) % 5)
                                                        for i in range(5)] + [(i, i + 5) for i in range(5)]
        pet = mat([[1 if (r, c) in edges or (c, r) in edges else 0 for c in range(10)]
                   for r in range(10)])
        _expect(inertia(pet)[0] == (6, 4, 0), "Petersen inertia")
        sy, _, D = inertia(mat(PY))
        _expect(sy == (1, 1, 0), f"sigma_y inertia {sy} {D}")
        _expect(inertia(mat([[1, I], [-I, 1]]))[0] == (1, 0, 1), "[[1,i],[-i,1]]")
        _expect(inertia(zeros(3, 3))[0] == (0, 0, 3), "zero")
        return "congruence: K_2..K_6 (1, n-1, 0), det S = +-1; Petersen (6, 4, 0); sigma_y (1, 1, 0)"

    def ldl_congruence_agree():
        seed, agree, stopped, completed = 12345, 0, 0, 0

        def rnd():
            nonlocal seed
            seed = (seed * 1103515245 + 12345) % (2 ** 31)
            return seed % 7 - 3
        for t in range(60):
            n = 1 + t % 4
            B = [[G(F(rnd(), 1 + abs(rnd())), F(rnd(), 2)) for _ in range(n)] for _ in range(n)]
            kind = t % 4
            if kind == 0:
                A = mmul(adj(B), B)
            elif kind == 1:
                A = madd(B, adj(B))
            elif kind == 2:
                A = scale(-1, mmul(adj(B), B))
            else:
                A = madd(B, adj(B))
                A[0][0] = G()
            l, c = psd_decision(A), decide_psd(A)
            _expect(l["psd"] == c["psd"], f"disagreement at trial {t}")
            agree += 1
            stopped += not l["psd"]
            completed += l["psd"]
        _expect(stopped > 8 and completed > 8, f"{completed}/{stopped}")
        return f"LDL* and congruence agree on {agree} Hermitian matrices ({completed} PSD, {stopped} not)"

    def tp_defect():
        ok = unit_kraus(2, 2, [ident(2)])
        _expect(apply(ok, diag([F(1, 2), F(1, 2)])) == diag([F(1, 2), F(1, 2)]), "identity")
        for ops, where in (([scale(2, ident(2))], "(0, 0)"),
                           ([diag([1, 1 - TINY])], "(1, 1)")):
            try:
                unit_kraus(2, 2, ops)
                raise AssertionError("defect admitted")
            except Refusal as exc:
                _expect(where in str(exc), str(exc))
        return "2I refused at (0, 0); diag(1, 1 - 10^-30) refused at (1, 1)"

    def depolarizing_values():
        dep = depolarizing_qubit(F(1, 5))
        _expect(apply(dep, diag([1, 0])) == diag([F(9, 10), F(1, 10)]), "dep(1/5)|0><0|")
        p, q = F(1, 5), F(1, 3)
        _expect(choi(compose(depolarizing_qubit(p), depolarizing_qubit(q))) ==
                choi(depolarizing_qubit(p + q - p * q)), "composition law")
        J3 = choi(depolarizing(3, F(1, 5)))
        admit_choi(J3, 3, 3)
        _expect(entanglement_fidelity(J3, 3) == F(37, 45) == F(4, 5) + F(1, 45), "37/45")
        _expect(apply(depolarizing(3, F(1, 5)), scale(F(1, 3), ident(3))) ==
                scale(F(1, 3), ident(3)), "maximally mixed fixed")
        a, b = apply(depolarizing_qubit(F(1, 2)), diag([1, 0])), apply(depolarizing_qubit(F(1, 2)), diag([0, 1]))
        _expect(trace_distance_diagonal(diag([1, 0]), diag([0, 1])) == 1 and
                trace_distance_diagonal(a, b) == F(1, 2), "contraction")
        return "dep(1/5)|0><0| = diag(9/10,1/10); dep(q)dep(p) = dep(p+q-pq); F_e = 37/45; D: 1 -> 1/2"

    def damping_values():
        ad = unit_kraus(2, 2, [diag([1, F(4, 5)]), [[0, F(3, 5)], [0, 0]]])
        _expect(apply(ad, diag([0, 1])) == diag([F(9, 25), F(16, 25)]), "amplitude damping")
        g = gad(F(2, 3), F(3, 7))
        th = diag([F(3, 7), F(4, 7)])
        _expect(apply(g, th) == th, "GAD thermal state")
        return "AD(9/25)|1><1| = diag(9/25, 16/25); GAD(2/3, 3/7) fixes diag(3/7, 4/7)"

    def choi_kraus_agree():
        dep = depolarizing_qubit(F(1, 3))
        J = choi(dep)
        rho = [[F(2, 3), G(F(1, 6), F(-1, 6))], [G(F(1, 6), F(1, 6)), F(1, 3)]]
        _expect(apply_choi(J, 2, 2, rho) == apply(dep, rho), "Choi apply")
        idJ = choi(unit_kraus(2, 2, [ident(2)]))
        _expect(idJ == mat([[1, 0, 0, 1], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]]), "Phi+")
        e = [[1, 0], [0, 0]]
        _expect(adjoint_apply(dep, e) == diag([F(5, 6), F(1, 6)]), "Heisenberg dual")
        return "Choi and Kraus agree on a coherent state; identity Choi = unnormalized Phi+"

    def round_trips():
        out = []
        for ch in (depolarizing(2, F(2, 7)), gad(F(2, 3), F(3, 7)),
                   unit_kraus(2, 2, [diag([1, I])], "S"),
                   unit_kraus(2, 3, [[[1, 0], [0, 1], [0, 0]]], "iso")):
            J = choi(ch)
            mn = kraus_from_choi(J, ch["d_in"], ch["d_out"])
            _expect(same_channel(mn, ch) and len(mn["terms"]) == grank(J), ch["label"])
            for i in range(ch["d_in"]):
                for j in range(ch["d_in"]):
                    E = unit(ch["d_in"], i, j)
                    _expect(apply_choi(J, ch["d_in"], ch["d_out"], E) == apply(ch, E) ==
                            apply(mn, E), "matrix units")
            out.append(len(mn["terms"]))
        tr = unit_kraus(2, 1, [[[1, 0]], [[0, 1]]], "trace")
        _expect(choi(tr) == ident(2) and apply(tr, diag([F(1, 4), F(3, 4)])) == ident(1), "trace")
        return f"Choi -> Kraus -> Choi on dep(2,2/7), GAD, S, isometry C2->C3: ranks {out}; trace Choi = I_2"

    def transpose_refused():
        swap = mat([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
        rep = choi_report(swap, 2, 2)
        _expect(rep["tp"] and not rep["psd"]["psd"], str(rep))
        verify_negative(swap, [0, 1, -1, 0], -2)
        rho = [[1, I], [-I, 0]]
        _expect(apply_choi(swap, 2, 2, rho) == [[G(1), -I], [I, G()]], "transpose")
        try:
            admit_choi(swap, 2, 2)
            raise AssertionError("SWAP admitted")
        except Refusal:
            pass
        return f"SWAP: Hermitian, Tr_out = I, refused; LDL* witness value {rep['psd']['value']}, (0,1,-1,0) -> -2"

    def stinespring_cases():
        try:
            stinespring(depolarizing_qubit(F(1, 5)))
            raise AssertionError("irrational weight accepted")
        except Refusal:
            pass
        full = depolarizing_qubit(1)
        V = stinespring(full)
        verify_isometry(V)
        rho = diag([F(2, 3), F(1, 3)])
        _expect(dilation_apply(V, 2, 4, rho) == apply(full, rho), "Tr_env")
        _expect(trace(complementary(V, 2, 4, rho)) == G(1), "complementary trace")
        out = []
        for ch in (depolarizing_qubit(F(1, 5)), gad(F(2, 3), F(3, 7)), depolarizing(2, F(2, 7))):
            W, metric, mn = weighted_stinespring(ch)
            r = len(metric)
            for i in range(2):
                for j in range(2):
                    E = unit(2, i, j)
                    _expect(dilation_apply(W, 2, r, E, metric) == apply(ch, E), "weighted apply")
            unit_ch = to_unit_weight(mn, 10_000)
            Vu = stinespring(unit_ch)
            verify_isometry(Vu)
            out.append((r, len(unit_ch["terms"])))
        return f"dep(1/5) plain dilation refused; dep(1) V*V = I; weighted (r, unit ops) = {out}"

    def h_third():
        h = mat(H3)
        _expect(mmul(adj(h), h) == scale(3, ident(2)), "H*H = 3I")
        w = admit_kraus(2, 2, [(F(1, 3), h)])
        _expect(kraus_rank(w) == 1, "Kraus rank")
        third = scale(F(1, 3), h)
        three = unit_kraus(2, 2, [third, third, third])
        two = unit_kraus(2, 2, [scale(G(F(1, 3), F(1, 3)), h), third])
        _expect(same_channel(three, w) and same_channel(two, w), "splits")
        _expect(not any(a * a + b * b == 3 for a in range(2) for b in range(2)), "3 = a^2 + b^2")
        try:
            unit_kraus(2, 2, [third])
            raise AssertionError("one copy admitted")
        except Refusal:
            pass
        try:
            to_unit_weight(w, 0)
            raise AssertionError("zero budget succeeded")
        except Refusal:
            pass
        u = to_unit_weight(w, 1000)
        _expect(same_channel(u, w), "unit split")
        return f"H*H = 3I, rank 1; one copy refused; three copies and (1+i)/3, 1/3 agree; split {len(u['terms'])} ops"

    def remix_padding():
        a0, a1 = diag([1, F(3, 5)]), [[0, F(4, 5)], [0, 0]]
        orig = unit_kraus(2, 2, [a0, a1])
        m0 = madd(scale(F(3, 5), a0), scale(F(4, 5), a1))
        m1 = madd(scale(F(-4, 5), a0), scale(F(3, 5), a1))
        rem = unit_kraus(2, 2, [m0, m1])
        pad = unit_kraus(2, 2, [a0, a1, zeros(2, 2)])
        _expect(choi(orig) == choi(rem) == choi(pad) and kraus_rank(pad) == 2, "Choi invariance")
        U = mat([[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]])
        _expect(mmul(kron(ident(2), U), stinespring(orig)) == stinespring(rem), "V' = (I x U) V")
        return "orthogonal remix and zero padding keep J; rank 2 with 3 operators; V' = (I (x) U) V"

    def instrument():
        z = admit_instrument(2, 2, [[diag([1, 0])], [diag([0, 1])]])
        rho = admit_density([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]])
        _expect(madd(effect(z, 0), effect(z, 1)) == ident(2), "effects sum to I")
        for o in range(2):
            _expect(psd_decision(effect(z, o))["psd"], "effect PSD")
            _expect(dilation_outcome_map(z, o, rho) == outcome_map(z, o, rho), "dilation")
            _expect(trace(outcome_map(z, o, rho)) == G(F(1, 2)), "probability")
        rect = admit_instrument(2, 3, [[[[1, 0], [0, 0], [0, 0]]],
                                       [[[0, 0], [0, 1], [0, 0]], [[0, 0], [0, 0], [0, 0]]],
                                       []])
        sig = admit_density(diag([F(1, 4), F(3, 4)]))
        probs = [trace(outcome_map(rect, o, sig)).re for o in range(3)]
        _expect(probs == [F(1, 4), F(3, 4), 0], str(probs))
        for o in range(3):
            _expect(dilation_outcome_map(rect, o, sig) == outcome_map(rect, o, sig), "rect")
        post = scale(1 / probs[1], outcome_map(rect, 1, sig))
        admit_density(post)
        return "Z instrument on |+>: p = 1/2, 1/2; rectangular C2->C3 with an empty outcome: p = 1/4, 3/4, 0"

    def densities():
        plus = admit_density([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]])
        mixed = admit_density(scale(F(1, 2), ident(2)))
        _expect(populations(plus) == populations(mixed) == [F(1, 2), F(1, 2)], "shadow")
        _expect(coherence_weight(plus) == F(1, 2) and coherence_weight(mixed) == 0, "coherence")
        for r in (plus, mixed):
            _expect(purity(r) == sum(p * p for p in populations(r)) + coherence_weight(r), "purity")
        zero, one = admit_density(diag([1, 0])), admit_density(diag([0, 1]))
        mix = mixture([(F(1, 3), zero), (F(2, 3), one)])
        prod = admit_density(kron(mix, zero))
        _expect(ptrace_second(prod, 2, 2) == mix and ptrace_first(prod, 2, 2) == zero, "ptrace")
        phi = admit_density(bell("phi+"))
        _expect(ptrace_second(phi, 2, 2) == mixed and purity(phi) == 1, "Bell marginal")
        _expect(not psd_decision(ptranspose_second(phi, 2, 2))["psd"], "Bell NPT")
        return "|+><+| and I/2: shadow (1/2, 1/2), coherence 1/2 vs 0; purity identity; partial traces"

    def retraction_case():
        ch, P, Q, r = retraction([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]])
        rho = admit_density(diag([1, 0]))
        q = trace(mmul(Q, rho)).re
        _expect(q == F(1, 2), "outside weight")
        for eta in (F(0), F(1, 3), F(1)):
            out = retraction_step(ch, rho, eta)
            _expect(trace(mmul(Q, out)).re == (1 - eta) * q, f"eta {eta}")
        _expect(apply(ch, rho) == P and same_channel(compose(ch, ch), ch), "idempotent")
        return "P = |+><+|: Kraus {P} u {P E_ij (I-P)}/1, TP; outside weight (1 - eta)/2; R R = R"

    def ppt_thresholds():
        _expect(is_ppt(werner(F(1, 3)), 2, 2) and not is_ppt(werner(F(1, 3) + TINY), 2, 2), "Werner")
        for d in (2, 3):
            f = F(1, d)
            _expect(is_ppt(isotropic(f, d), d, d) and not is_ppt(isotropic(f + TINY, d), d, d), f"iso {d}")
        conc = []
        for p in (F(0), F(1, 3), F(1, 2), F(1)):
            spec = sorted({(1 + 3 * p) / 4, (1 - p) / 4})
            c = concurrence_spin_flip_invariant(werner(p), spec)
            _expect(c == max(F(0), (3 * p - 1) / 2), f"concurrence {p}")
            conc.append(c)
        return ("Werner PPT at 1/3, not at 1/3 + 10^-30; isotropic d = 2, 3 at 1/d; C = "
                + ", ".join(str(c) for c in conc))

    def census():
        ids = [unit_kraus(2, 2, [ident(2)]),
               admit_kraus(2, 2, [(F(2, 3), ident(2)), (F(1, 3), PX)]),
               admit_kraus(2, 2, [(F(3, 4), ident(2)), (F(1, 4), PZ)]),
               admit_kraus(2, 2, [(F(2, 3), ident(2)), (F(1, 3), PY)]),
               depolarizing_qubit(F(1, 3)), depolarizing_qubit(F(1, 7)),
               unit_kraus(2, 2, [diag([1, 0]), diag([0, 1])])]
        zz = kron(mat(PZ), mat(PZ))
        ids.append(unit_kraus(4, 4, [scale(F(1, 2), madd(ident(4), zz)),
                                     scale(F(1, 2), msub(ident(4), zz))]))
        ranks, declared, choi_c, dil_c = [], [], [], []
        for ch in ids:
            J = choi(ch)
            ranks.append(grank(J))
            declared.append(1 if all(is_rational_matrix(k) for _, k in ch["terms"]) else 4)
            choi_c.append(1 if is_rational_matrix(J) else 4)
            unit_ch = to_unit_weight(kraus_from_choi(J, ch["d_in"], ch["d_out"]), 100_000)
            dil_c.append(1 if is_rational_matrix(stinespring(unit_ch)) else 4)
        _expect(ranks == [1, 2, 2, 2, 4, 4, 2, 2], str(ranks))
        _expect(declared == [1, 1, 1, 4, 4, 4, 1, 1], str(declared))
        _expect(choi_c == dil_c == [1] * 8, str((choi_c, dil_c)))
        s = unit_kraus(2, 2, [diag([1, I])])
        J = choi(s)
        su = to_unit_weight(kraus_from_choi(J, 2, 2), 100)
        _expect((1 if is_rational_matrix(J) else 4, 1 if is_rational_matrix(stinespring(su)) else 4,
                 grank(J)) == (4, 4, 1), "S gate")
        for a, b in ((3, 4), (1, 12), (25, 28), (1, 28)):
            cnt, c = redundant_split(a, b)
            _expect(cnt * c * c == F(a, b), "a/b = ab (1/b)^2")
        return f"census ranks {ranks}, declared conductors {declared}, Choi = dilation = 1; S gate (4, 4, 1)"

    def ancilla():
        vals = [F(9, 14), F(4, 14), F(1, 14)]
        exp = {1: (F(1, 2), 3, F(5, 14)), 2: (F(85, 98), 2, F(1, 14)), 3: (F(1), 1, F(0))}
        for m, (pu, rk, ds) in exp.items():
            c = ancilla_capacity([(1, vals)], [m])
            _expect((c["purity"], c["rank"], c["distance"]) == (pu, rk, ds), str(c))
            sig = ancilla_attainer(vals, m)
            _expect(psd_decision(sig)["psd"] and ptrace_second(sig, 3, m) == diag(vals), "attainer")
            _expect(trace(mmul(sig, sig)).re == pu and grank(sig) == rk, "attainer values")
        c2 = ancilla_capacity([(1, vals)], [2])
        _expect(c2["separable_purity"] == F(1, 2) and c2["separable_distance"] == F(5, 14), str(c2))
        floors = ((c2["purity"] - c2["separable_purity"]) / 2,
                  (c2["separable_distance"] - c2["distance"]) / 2)
        _expect(floors == (F(9, 49), F(1, 7)), str(floors))
        sectors = [(F(3, 5), [F(3, 4), F(1, 4)]), (F(2, 5), [F(1)])]
        cl, qu = ancilla_capacity(sectors, [1, 1]), ancilla_capacity(sectors, [2])
        _expect((cl["purity"], cl["rank"], cl["distance"]) == (F(77, 200), 3, F(11, 20)), str(cl))
        _expect((qu["purity"], qu["rank"], qu["distance"]) == (F(13, 25), 2, F(2, 5)), str(qu))
        _expect(qu == ancilla_capacity(sectors, [1, 2, 2, 1]), "largest block only")
        table = {1: (F(1, 6), 6, F(5, 6)), 2: (F(1, 3), 3, F(2, 3)), 3: (F(1, 2), 2, F(1, 2)),
                 6: (F(1), 1, F(0)), 4: (F(5, 9), 2, F(1, 3))}
        for m, row in table.items():
            c = ancilla_capacity([(1, [F(1, 6)] * 6)], [m])
            _expect((c["purity"], c["rank"], c["distance"]) == row, f"I6/6 m={m}")
        for K in range(1, 13):
            for m in range(1, 5):
                q, r = divmod(K, m)
                c = ancilla_capacity([(1, [F(1, K)] * K)], [m])
                _expect(c["purity"] == F(q * m * m + r * r, K * K) and
                        c["distance"] == 1 - F(min(m, K), K), f"K={K}, m={m}")
        return "diag(9,4,1)/14: 1/2, 85/98, 1 with attainers; floors 9/49, 1/7; 77/200 vs 13/25; I6/6 table"

    return [("ldl_negative_witnesses", ldl_witnesses),
            ("ldl_psd_and_leading_minor_trap", ldl_psd_and_trap),
            ("congruence_inertia_certificates", congruence_inertia),
            ("ldl_and_congruence_agree", ldl_congruence_agree),
            ("kraus_tp_defect_refused_exactly", tp_defect),
            ("depolarizing_exact_values", depolarizing_values),
            ("amplitude_damping_and_gad", damping_values),
            ("choi_and_kraus_agree", choi_kraus_agree),
            ("choi_kraus_round_trips", round_trips),
            ("transpose_choi_refused", transpose_refused),
            ("stinespring_plain_and_weighted", stinespring_cases),
            ("h_third_rank_one_two_unit_split", h_third),
            ("kraus_remix_and_padding", remix_padding),
            ("instrument_dilation", instrument),
            ("density_coherence_weight", densities),
            ("retraction_channel", retraction_case),
            ("werner_isotropic_ppt_thresholds", ppt_thresholds),
            ("channel_census", census),
            ("ancilla_capacity", ancilla)]


def _refusal_cases():
    A = mat([[2, 1], [1, 3]])
    S, D = congruence(A)
    swap = mat([[1, 0, 0, 0], [0, 0, 1, 0], [0, 1, 0, 0], [0, 0, 0, 1]])
    adJ = choi(unit_kraus(2, 2, [diag([1, F(4, 5)]), [[0, F(3, 5)], [0, 0]]]))
    # complete (trace preserving) but a different channel: refused at the Choi comparison
    forged_terms = [(1, ident(2))]
    return [
        ("refusal:float_entry", lambda: mat([[0.5, 0], [0, 0.5]])),
        ("refusal:non_hermitian_choi", lambda: choi_report(
            [[1, 0, 0, I], [0, 0, 0, 0], [0, 0, 0, 0], [1, 0, 0, 1]], 2, 2)),
        ("refusal:tp_defect_1e-30", lambda: unit_kraus(2, 2, [diag([1, 1 - TINY])])),
        ("refusal:negative_weight", lambda: admit_kraus(1, 1, [(-1, [[1]])])),
        ("refusal:empty_kraus", lambda: admit_kraus(2, 2, [])),
        ("refusal:kraus_shape", lambda: unit_kraus(2, 2, [ident(3)])),
        ("refusal:zero_dimension", lambda: unit_kraus(0, 2, [ident(2)])),
        ("refusal:choi_not_cp", lambda: admit_choi(swap, 2, 2)),
        ("refusal:choi_not_tp", lambda: admit_choi(scale(2, choi(unit_kraus(2, 2, [ident(2)]))), 2, 2)),
        ("refusal:irrational_stinespring", lambda: stinespring(depolarizing_qubit(F(1, 5)))),
        ("refusal:split_budget", lambda: to_unit_weight(admit_kraus(2, 2, [(F(1, 3), H3)]), 0)),
        ("refusal:composition_mismatch", lambda: compose(unit_kraus(2, 3, [[[1, 0], [0, 1], [0, 0]]]),
                                                         depolarizing_qubit(F(1, 2)))),
        ("refusal:density_not_psd", lambda: admit_density([[F(3, 2), 0], [0, F(-1, 2)]])),
        ("refusal:density_trace", lambda: admit_density(diag([F(1, 2), F(1, 3)]))),
        ("refusal:not_projector", lambda: retraction([[1, 1], [0, 0]])),
        ("refusal:step_out_of_range", lambda: retraction_step(
            retraction(diag([1, 0]))[0], diag([0, 1]), 2)),
        ("refusal:nondiagonal_trace_distance", lambda: trace_distance_diagonal(
            [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]], diag([1, 0]))),
        ("refusal:wrong_spectrum", lambda: verify_spectrum(mat(PY), [1])),
        ("refusal:ancilla_weights", lambda: ancilla_capacity([(F(1, 2), [1]), (F(1, 3), [1])], [2])),
        ("refusal:forged_psd_certificate", lambda: verify_psd_cert(swap, ident(4), [1, 1, 1, 1])),
        ("refusal:forged_negative_witness", lambda: verify_negative(ident(2), [1, 0], -1)),
        ("refusal:forged_congruence_singular", lambda: verify_congruence(A, zeros(2, 2), [0, 0])),
        ("refusal:forged_congruence_diagonal", lambda: verify_congruence(A, S, [99, D[1]])),
        ("refusal:forged_kraus_family", lambda: verify_kraus_choi(adJ, 2, 2, forged_terms)),
        ("refusal:forged_square_split", lambda: verify_split(F(1, 3), [F(1, 3), F(1, 3)])),
        ("refusal:forged_isometry", lambda: verify_isometry([[1, 0], [0, 0], [0, 0], [0, 1]], [1, 2])),
        # SWAP (the transpose map) as a "Kraus family" with one negative weight: TP and
        # Choi equality hold, nonnegativity does not
        ("refusal:forged_kraus_negative_weight_swap", lambda: verify_kraus_choi(
            swap, 2, 2, [(1, unit(2, 0, 0)), (1, unit(2, 1, 1)),
                         (F(1, 2), madd(unit(2, 1, 0), unit(2, 0, 1))),
                         (F(-1, 2), msub(unit(2, 1, 0), unit(2, 0, 1)))])),
        ("refusal:forged_tp_negative_weight", lambda: verify_kraus_tp(
            2, 2, [(2, ident(2)), (-1, ident(2))])),
        ("refusal:forged_kraus_oversized", lambda: verify_kraus_choi(
            adJ, 2, 2, [(1, [[1, 0, 7], [0, F(4, 5), 0]]), (1, [[0, F(3, 5), 0], [0, 0, 0]])])),
        ("refusal:forged_kraus_too_narrow", lambda: verify_kraus_tp(2, 2, [(1, [[1], [0]])])),
        ("refusal:forged_isometry_indefinite_metric", lambda: verify_isometry(
            [[1, 0], [1, 0], [0, 1], [0, 1]], [2, -1])),
        ("refusal:forged_isometry_zero_metric", lambda: verify_isometry(
            [[1, 0], [3, 5], [0, 1], [9, 7]], [1, 0])),
        ("refusal:forged_split_complex", lambda: verify_split(1, [2, I, I, I])),
        ("refusal:forged_split_float", lambda: verify_split(1, [0.5] * 4)),
        ("refusal:forged_congruence_det_four", lambda: verify_congruence(
            A, [[2, -1], [0, 2]], [8, 10])),
        ("refusal:psd_ragged_matrix", lambda: psd_decision([[1, 2], [2]])),
        ("refusal:psd_empty_matrix", lambda: psd_decision([])),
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
