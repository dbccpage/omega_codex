#!/usr/bin/env python3
"""Exact trace-norm certificates and qubit channel geometry over Q(i): primal splits and dual
witnesses, sign certificates with Jordan parts and Helstrom effects, the trace-zero dual ball
(commuting transport plans and the spectral diameter), Heisenberg-picture contraction
certificates, the CPTP difference-transport channel, the affine Bloch map with its
Fujiwara-Algoet test, the rational noisy-history Bloch replay, and the operator
trace-distance quotient with the K_{2,3} repair-space gap. Every figure is
FINITE_COMPUTATION over int and fractions.Fraction (Gaussian rationals as pairs); no float is
accepted. Irrational qubit trace norms are carried as exact surds c sqrt(r).

Sources (read-only references at pinned revisions; the statements are reconstructed, no
legacy module is imported or copied):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120:
  code/rust/core_quantum_physics/src/trace_norm_certificate.rs (TraceNormCertificate,
  SignCertificate, within_operator_ball, qubit_polar_pairing, sum_zero_dual_pair,
  dual_ball_value); difference_transport_channel.rs (the measure-and-prepare map
  Z -> Tr(PZ) A + Tr((I-P)Z) B and embedding_pair); qubit_bloch_map.rs (T_ij =
  Tr(sigma_i E(sigma_j))/2, the affine Choi matrix, unital_diagonal_is_cp, I - T^T T);
  trace_distance_quotient.rs (primal and dual certificates for both repair spaces, the
  cycle certificates); the tests code/rust/tests/core_quantum_physics/adversarial_challenge_m4.rs,
  channels/trace_norm_transport_audit.rs, channels/cptp_trace_norm_geometry.rs,
  groups_completion.rs (choi_positivity_matches_kraus_damping_and_keeps_fujiwara_left_sides)
  and entanglement/bit_shadow.rs (bloch_contraction_does_not_characterise_dissipation).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795: code/rust/src/qm/campaigns/qc_self_obstruction.rs
  and code/python/src/qm/qc_self_obstruction.py (rot_z, rot_x, bloch_step, unitary_about,
  matrix_step, depth_until_below, decay_le_inv_holds), lean4/QcEntropySink.lean.

Reused, not rewritten: the exact Q(i) matrix kernel of scripts/check_exact_channel_kernel.py
(T16): Gaussian rationals, matrix algebra, the LDL* PSD decision with its re-verified
certificates, Kraus admission, Choi matrices and their admission, adjoint channels, the
spectrum check and rank.

Builders: sign_from_spectrum, sign_certificate_from_spectrum, nw_plan, difference_transport,
embedding_pair, bloch_map_from_kraus, cycle_certificates. Independent re-checkers that never
call a builder: verify_trace_norm_cert (H = P - N, P, N PSD, I -+ W PSD, Tr(WH) = Tr P + Tr N),
verify_sign_cert (S = S*, S^2 = I, SX = XS, SX PSD), verify_plan (nonnegative entries in range,
outflow = x, spread <= 1, attained = mass), verify_heisenberg, admit_choi plus a replay of the
transported difference, quotient_upper / quotient_lower / certify. Weak duality
Tr(WH) <= ||H||_1 <= Tr P + Tr N is the standard inequality the zero gap relies on; it is
cited, not recomputed.

Not computed: irrational spectra beyond the qubit surd form (refused); real-valued data; the
general selection theorem for trace-norm uniqueness (only its construction, replayed on
instances: equal trace norms are carried both ways); the LP solver of the diagonal quotient
(certificates are supplied and re-checked).

Usage: python3 scripts/check_trace_norm_bloch.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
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
_spec = importlib.util.spec_from_file_location(
    "_exact_channel_kernel_check", ROOT / "scripts" / "check_exact_channel_kernel.py")
_ck = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_ck)

G, gq, Refusal = _ck.G, _ck.gq, _ck.Refusal
mat, shape, zeros, scale, msub, trace, diag, unit = (
    _ck.mat, _ck.shape, _ck.zeros, _ck.scale, _ck.msub, _ck.trace, _ck.diag, _ck.unit)
mmul, adj, kron, madd, ident = _ck.mmul, _ck.adj, _ck.kron, _ck.madd, _ck.ident
require_hermitian, psd_decision, grank = _ck.require_hermitian, _ck.psd_decision, _ck.grank
admit_kraus, unit_kraus, apply, adjoint_apply = (
    _ck.admit_kraus, _ck.unit_kraus, _ck.apply, _ck.adjoint_apply)
choi, apply_choi, admit_choi, verify_spectrum = (
    _ck.choi, _ck.apply_choi, _ck.admit_choi, _ck.verify_spectrum)
PX, PY, PZ = _ck.PX, _ck.PY, _ck.PZ
F = Fraction
I = G(0, 1)
_rat = _ck._rat


def _expect(cond, msg):
    """Explicit check that stays active under python -O."""
    if not cond:
        raise AssertionError(msg)


def rm(rows, den=1):
    return mat([[F(x, den) for x in r] for r in rows])


def dm(vals, den=1):
    return diag([F(x, den) for x in vals])


def is_psd(a):
    return psd_decision(a)["psd"]


def is_pd(a):
    d = psd_decision(a)
    return d["psd"] and all(x > 0 for x in d["D"])


def rtrace(a, b):
    """Tr(AB) of Hermitian matrices, required real."""
    t = trace(mmul(a, b))
    if t.im != 0:
        raise Refusal("trace of a Hermitian product is not real")
    return t.re


# ---------------------------------------------------------------- trace-norm certificates
def verify_trace_norm_cert(H, P, N, W):
    """Re-checker: H = P - N, P, N PSD, -I <= W <= I and Tr(WH) = Tr P + Tr N. Returns ||H||_1."""
    H = mat(H)
    n = require_hermitian(H, "operator")
    for name, m in (("positive part", P), ("negative part", N), ("witness", W)):
        if require_hermitian(mat(m), name) != n:
            raise Refusal(f"{name} has the wrong size")
    P, N, W = mat(P), mat(N), mat(W)
    if msub(P, N) != H:
        raise Refusal("P - N does not reproduce the operator")
    if not is_psd(P):
        raise Refusal("positive part is not PSD")
    if not is_psd(N):
        raise Refusal("negative part is not PSD")
    if not (is_psd(msub(ident(n), W)) and is_psd(madd(ident(n), W))):
        raise Refusal("witness lies outside the operator unit ball")
    primal = trace(P).re + trace(N).re
    if trace(mmul(W, H)) != G(primal):
        raise Refusal(f"duality gap: primal {primal}, dual {trace(mmul(W, H))}")
    return primal


def spectral_projectors(H, spectrum):
    """Lagrange projectors of a declared distinct rational spectrum, checked by T16's
    verify_spectrum (product vanishes, every projector nonzero)."""
    H = mat(H)
    n = require_hermitian(H)
    mult = verify_spectrum(H, spectrum)
    if sum(mult.values()) != n:
        raise Refusal("declared spectrum incomplete")
    ls = [_rat(x) for x in spectrum]
    out = []
    for j, lj in enumerate(ls):
        Pj = ident(n)
        for i, li in enumerate(ls):
            if i != j:
                Pj = scale(F(1) / (lj - li), mmul(Pj, msub(H, scale(li, ident(n)))))
        out.append((lj, Pj))
    return out


def sign_from_spectrum(H, spectrum):
    """Builder: P = sum_{l>0} l P_l, N = sum_{l<0} -l P_l, W = sum sign(l) P_l (0 on the kernel)."""
    H = mat(H)
    n = len(H)
    P, N, W = zeros(n, n), zeros(n, n), zeros(n, n)
    for l, Pl in spectral_projectors(H, spectrum):
        if l > 0:
            P = madd(P, scale(l, Pl))
        elif l < 0:
            N = madd(N, scale(-l, Pl))
        W = madd(W, scale((l > 0) - (l < 0), Pl))
    return {"P": P, "N": N, "W": W, "norm": verify_trace_norm_cert(H, P, N, W)}


def verify_sign_cert(X, S):
    """Re-checker: S = S*, S^2 = I, SX = XS, SX PSD; then |X| = SX, X+- = (|X| +- X)/2 and the
    zero-gap certificate (X+, X-, S). Returns the parts and ||X||_1."""
    X, S = mat(X), mat(S)
    n = require_hermitian(X, "matrix")
    if shape(S) != (n, n):
        raise Refusal("sign operator has the wrong size")
    if any(S[i][j] != S[j][i].conj() for i in range(n) for j in range(n)):
        raise Refusal("sign operator is not Hermitian")
    if mmul(S, S) != ident(n):
        raise Refusal("sign operator does not square to the identity")
    A = mmul(S, X)
    if A != mmul(X, S):
        raise Refusal("sign operator does not commute with the matrix")
    if not is_psd(A):
        raise Refusal("sign operator times the matrix is not PSD")
    Xp, Xm = scale(F(1, 2), madd(A, X)), scale(F(1, 2), msub(A, X))
    norm = verify_trace_norm_cert(X, Xp, Xm, S)
    return {"abs": A, "plus": Xp, "minus": Xm, "sign": S, "norm": norm,
            "helstrom": scale(F(1, 2), madd(ident(n), S))}


def sign_certificate_from_spectrum(X, spectrum):
    """Builder: +1 on the nonnegative eigenvalues (kernel included), -1 on the others."""
    X = mat(X)
    n = len(X)
    S = zeros(n, n)
    for l, Pl in spectral_projectors(X, spectrum):
        S = msub(S, Pl) if l < 0 else madd(S, Pl)
    return verify_sign_cert(X, S)


def helstrom(rho0, rho1, effect):
    """Equal priors: success 1/2 + Tr(E (rho0 - rho1)) / 2, E checked to be an effect."""
    n = len(effect)
    if not (is_psd(effect) and is_psd(msub(ident(n), effect))):
        raise Refusal("not an effect")
    return F(1, 2) + rtrace(effect, msub(mat(rho0), mat(rho1))) / 2


def within_ball(M, c, r):
    """||M - cI||_op <= r by two exact PSD decisions."""
    M = mat(M)
    n = require_hermitian(M)
    sh = msub(M, scale(c, ident(n)))
    R = scale(r, ident(n))
    return is_psd(msub(R, sh)) and is_psd(madd(R, sh))


def _eigen(M, v):
    v = [gq(x) for x in v]
    nsq = sum((x.norm_sq() for x in v), F(0))
    if nsq == 0:
        raise Refusal("zero vector is not an eigenvector")
    Mv = [sum((M[i][j] * v[j] for j in range(len(v))), G()) for i in range(len(v))]
    lam = sum((v[i].conj() * Mv[i] for i in range(len(v))), G())
    lam = lam.re / nsq
    if Mv != [lam * x for x in v]:
        raise Refusal("vector is not an eigenvector")
    return lam, nsq, v


def dual_ball_value(M, top, bottom):
    """(l_max - l_min, X): declared eigenvectors, extremality by the ball test
    ||M - cI||_op <= (l_max - l_min)/2; X = uu*/|u|^2 - vv*/|v|^2 attains the value."""
    M = mat(M)
    n = require_hermitian(M)
    hi, nt, u = _eigen(M, top)
    lo, nb, v = _eigen(M, bottom)
    if hi < lo or not within_ball(M, (hi + lo) / 2, (hi - lo) / 2):
        raise Refusal("declared eigenvalues are not the extreme ones")
    if hi == lo:
        return F(0), zeros(n, n)
    X = msub(scale(F(1) / nt, _ck.outer(u, u)), scale(F(1) / nb, _ck.outer(v, v)))
    return hi - lo, X


# ---------------------------------------------------------------- commuting dual ball
def nw_plan(x):
    """Builder: m = sign(x)/2 and the north-west-corner plan from x+ to x-."""
    x = [_rat(v) for v in x]
    if not x or sum(x) != 0:
        raise Refusal("vector is empty or does not sum to zero")
    m = [F(1, 2) if v > 0 else F(-1, 2) if v < 0 else F(0) for v in x]
    sup = [[i, v] for i, v in enumerate(x) if v > 0]
    dem = [[j, -v] for j, v in enumerate(x) if v < 0]
    s = d = 0
    plan = []
    while s < len(sup) and d < len(dem):
        mv = min(sup[s][1], dem[d][1])
        plan.append((sup[s][0], dem[d][0], mv))
        sup[s][1] -= mv
        dem[d][1] -= mv
        s += sup[s][1] == 0
        d += dem[d][1] == 0
    return m, plan


def plan_pairing(plan, m):
    out = F(0)
    for i, j, y in plan:
        if not (0 <= i < len(m) and 0 <= j < len(m)):
            raise Refusal("plan index beyond the vector")
        out += y * (m[i] - m[j])
    return out


def verify_plan(x, m, plan):
    """Re-checker: entries nonnegative and in range, outflow = x, spread(m) <= 1 and
    <m, x> = mass. Then every m' of spread <= 1 has <m', x> = sum y (m'_i - m'_j) <= mass."""
    x = [_rat(v) for v in x]
    n = len(x)
    if len(m) != n:
        raise Refusal("maximizer has the wrong length")
    out = [F(0)] * n
    for i, j, y in plan:
        y = _rat(y)
        if not (0 <= i < n and 0 <= j < n) or y < 0:
            raise Refusal("plan entry negative or out of range")
        out[i] += y
        out[j] -= y
    if out != x:
        raise Refusal("plan does not reproduce the vector")
    mass = sum((_rat(y) for _, _, y in plan), F(0))
    if max(m) - min(m) > 1 or sum(a * b for a, b in zip(m, x)) != mass:
        raise Refusal("maximizer has spread above one or does not attain the plan mass")
    return mass


# ---------------------------------------------------------------- qubit surds
def surd(q):
    """sqrt(q) for rational q >= 0 as (c, r): c sqrt(r), r squarefree."""
    q = _rat(q)
    if q < 0:
        raise Refusal("negative radicand")
    n = q.numerator * q.denominator
    c, r, f = 1, 1, 2
    while f * f <= n:
        while n % (f * f) == 0:
            n //= f * f
            c *= f
        f += 1
    r = n
    return (F(c, q.denominator), r) if q else (F(0), 1)


def half_trace_norm_2x2(X):
    """Trace-zero Hermitian 2x2: X^2 = q I with q = Tr(X^2)/2 (checked), so
    (1/2)||X||_1 = sqrt(q); returned as a surd."""
    X = mat(X)
    if require_hermitian(X) != 2:
        raise Refusal("a 2x2 matrix is required")
    if trace(X) != G():
        raise Refusal("not trace-zero")
    q = trace(mmul(X, X)).re / 2
    if mmul(X, X) != scale(q, ident(2)):
        raise Refusal("X^2 is not scalar")
    return surd(q)


# ---------------------------------------------------------------- Heisenberg contraction
def verify_heisenberg(ch, Z, W, Zsign):
    """W a sign witness of Lambda(Z) and Lambda*(W) in the unit ball give
    ||Lambda Z||_1 = Tr(Lambda*(W) Z) <= ||Z||_1. Returns (||Lambda Z||_1, ||Z||_1)."""
    out = verify_sign_cert(apply(ch, Z), W)
    pulled = adjoint_apply(ch, W)
    if not within_ball(pulled, 0, 1):
        raise Refusal("pulled-back witness lies outside the operator unit ball")
    if rtrace(pulled, mat(Z)) != out["norm"]:
        raise Refusal("Heisenberg pairing differs from the output trace norm")
    zin = verify_sign_cert(Z, Zsign)["norm"]
    if out["norm"] > zin:
        raise Refusal("trace norm increased")
    return out["norm"], zin


def depolarizing_choi(d, p):
    """(1 - p) |Omega><Omega| + p I/d, unnormalized Omega = sum |ii> (any rational p)."""
    p = _rat(p)
    n = d * d
    J = [[G((1 - p) if (a % (d + 1) == 0 and b % (d + 1) == 0) else 0) for b in range(n)]
         for a in range(n)]
    return madd(J, scale(p / d, ident(n)))


def gell_mann(d):
    out = []
    for j in range(d):
        for k in range(j + 1, d):
            s = zeros(d, d)
            s[j][k] = s[k][j] = G(1)
            a = zeros(d, d)
            a[j][k], a[k][j] = G(0, -1), G(0, 1)
            out += [s, a]
    for l in range(1, d):
        out.append(diag([1] * l + [-l] + [0] * (d - l - 1)))
    return out


# ---------------------------------------------------------------- difference transport
def difference_transport(Xc, Yc):
    """Builder: t = ||X||_1/2, s = ||Y||_1/2, P = (I + S_X)/2, A = (Y+ + (t-s) I/n)/t,
    B = (Y- + (t-s) I/n)/t, J = P^T (x) A + (I-P)^T (x) B; admitted by T16 admit_choi and
    replayed on X."""
    X = msub(Xc["plus"], Xc["minus"])
    Y = msub(Yc["plus"], Yc["minus"])
    n = len(X)
    if len(Y) != n:
        raise Refusal("source and target act on different dimensions")
    if trace(X) != G() or trace(Y) != G():
        raise Refusal("source or target is not trace-zero")
    t, s = Xc["norm"] / 2, Yc["norm"] / 2
    if t == 0:
        raise Refusal("the source difference is zero")
    if s > t:
        raise Refusal(f"target trace norm {Yc['norm']} exceeds source {Xc['norm']}")
    slack = scale((t - s) / n, ident(n))
    A = scale(1 / t, madd(Yc["plus"], slack))
    B = scale(1 / t, madd(Yc["minus"], slack))
    P = Xc["helstrom"]
    T = lambda m: [list(r) for r in zip(*m)]  # noqa: E731
    J = madd(kron(T(P), A), kron(T(msub(ident(n), P)), B))
    admit_choi(J, n, n)
    if apply_choi(J, n, n, X) != Y:
        raise Refusal("the constructed channel does not send the source to the target")
    return J


def self_signed(m):
    return verify_sign_cert(m, m)


def embedding_pair(n, m):
    if n < 1 or n > m:
        raise Refusal("embedding needs 1 <= n <= m")
    V = [[G(int(i == j)) for j in range(n)] for i in range(m)]
    ret = [adj(V)]
    for k in range(n, m):
        D = [[G(0)] * m for _ in range(n)]
        D[0][k] = G(1)
        ret.append(D)
    return unit_kraus(n, m, [V], "embed"), unit_kraus(m, n, ret, "retract")


# ---------------------------------------------------------------- Bloch maps
SIG = [mat(PX), mat(PY), mat(PZ)]


def bloch_map_from_kraus(ops):
    """Builder: T_ij = Tr(sigma_i E(sigma_j))/2, t_i = Tr(sigma_i E(I))/2 (unit weights)."""
    if not ops:
        raise Refusal("a map needs at least one Kraus operator")
    for idx, k in enumerate(ops):
        if shape(mat(k)) != (2, 2):
            raise Refusal(f"Kraus operator {idx} is not 2x2")
    ch = unit_kraus(2, 2, ops, "bloch")
    T = [[rtrace(SIG[i], apply(ch, SIG[j])) / 2 for j in range(3)] for i in range(3)]
    t = [rtrace(SIG[i], apply(ch, ident(2))) / 2 for i in range(3)]
    return T, t, ch


def affine_image(T, t, X):
    """Image of any 2x2 X under the affine map: (tr X (I + t.sigma) + sum T_ij Tr(sigma_j X) sigma_i)/2."""
    trX = trace(X)
    out = scale(trX, ident(2))
    for i in range(3):
        coef = trX * t[i] + sum((trace(mmul(SIG[j], X)) * T[i][j] for j in range(3)), G())
        out = madd(out, scale(coef, SIG[i]))
    return scale(F(1, 2), out)


def affine_choi(T, t):
    J = zeros(4, 4)
    for a in range(2):
        for b in range(2):
            blk = affine_image(T, t, unit(2, a, b))
            for i in range(2):
                for j in range(2):
                    J[2 * a + i][2 * b + j] = blk[i][j]
    return J


def bloch_is_cp(T, t):
    return is_psd(affine_choi(T, t))


def admit_affine(T, t):
    if not bloch_is_cp(T, t):
        raise Refusal("the affine Bloch map is not completely positive")
    return T, t


def fujiwara_algoet(l):
    l1, l2, l3 = (_rat(x) for x in l)
    return abs(l1 + l2) <= 1 + l3 and abs(l1 - l2) <= 1 - l3


def gram_defect(T):
    return [[F(int(i == j)) - sum(T[k][i] * T[k][j] for k in range(3)) for j in range(3)]
            for i in range(3)]


def bapply(T, t, r):
    return [sum(T[i][j] * r[j] for j in range(3)) + t[i] for i in range(3)]


def rank3(T):
    return grank(mat(T))


# ---------------------------------------------------------------- rational noisy histories
def is_rot(R):
    return all(sum(R[k][i] * R[k][j] for k in range(3)) == (1 if i == j else 0)
               for i in range(3) for j in range(3))


def rot_z(c, s):
    c, s = _rat(c), _rat(s)
    if c * c + s * s != 1:
        raise Refusal("c^2 + s^2 = 1 is required")
    return [[c, -s, F(0)], [s, c, F(0)], [F(0), F(0), F(1)]]


def rot_x(c, s):
    c, s = _rat(c), _rat(s)
    if c * c + s * s != 1:
        raise Refusal("c^2 + s^2 = 1 is required")
    return [[F(1), F(0), F(0)], [F(0), c, -s], [F(0), s, c]]


def bloch_step(p, R, r):
    if not is_rot(R):
        raise Refusal("a rational rotation (R^T R = I) is required")
    p = _rat(p)
    return [(1 - p) * sum(R[i][j] * r[j] for j in range(3)) for i in range(3)]


def sq_dist(r, s):
    return sum((a - b) ** 2 for a, b in zip(r, s))


def unitary_about(axis, c, s):
    c, s = _rat(c), _rat(s)
    if c * c + s * s != 1 or axis not in ("x", "z"):
        raise Refusal("c^2 + s^2 = 1 and axis x or z are required")
    if axis == "z":
        return mat([[G(c, -s), 0], [0, G(c, s)]])
    return mat([[c, G(0, -s)], [G(0, -s), c]])


def bloch_matrix(r):
    return scale(F(1, 2), madd(ident(2), pauli_part(r)))


def pauli_part(v):
    x, y, z = v
    return mat([[z, G(x, -y)], [G(x, y), -z]])


def bloch_of_matrix(rho):
    return [2 * rho[0][1].re, -2 * rho[0][1].im, rho[0][0].re - rho[1][1].re]


def matrix_step(p, U, rho):
    p = _rat(p)
    m = mmul(mmul(U, rho), adj(U))
    return madd(scale(1 - p, m), scale(p * trace(m) * F(1, 2), ident(2)))


def depth_until_below(p, delta, max_depth):
    p, delta = _rat(p), _rat(delta)
    if not (0 < p < 1) or delta <= 0:
        raise Refusal("0 < p < 1 and delta > 0 are required")
    x, t = F(1), 0
    while x > delta:
        t += 1
        if t > max_depth:
            return None
        x *= 1 - p
    return t


# ---------------------------------------------------------------- operator trace quotient
def make_packet(nv, edges, weights, dim, defects):
    if dim < 2:
        raise Refusal("defect dimension must be at least 2")
    if len(defects) != len(edges) or len(weights) != len(edges):
        raise Refusal("one defect and one weight per edge")
    for e, (a, b) in enumerate(edges):
        if not (0 <= a < nv and 0 <= b < nv) or a == b:
            raise Refusal(f"edge {e} is not an oriented non-loop edge")
    ds = []
    for e, d in enumerate(defects):
        d = mat(d)
        if require_hermitian(d) != dim or trace(d) != G():
            raise Refusal(f"defect on edge {e} is not Hermitian trace-zero of the declared size")
        ds.append(d)
    if any(_rat(w) <= 0 for w in weights):
        raise Refusal("weights must be positive")
    return {"nv": nv, "edges": edges, "w": [_rat(w) for w in weights], "n": dim, "d": ds}


def residuals(pk, pot):
    if len(pot) != pk["nv"]:
        raise Refusal("one potential per vertex")
    for v, a in enumerate(pot):
        if require_hermitian(mat(a)) != pk["n"]:
            raise Refusal(f"potential at vertex {v} has the wrong size")
    return [msub(pk["d"][e], msub(mat(pot[b]), mat(pot[a])))
            for e, (a, b) in enumerate(pk["edges"])]


def divergence(pk, obs):
    n = pk["n"]
    div = [zeros(n, n) for _ in range(pk["nv"])]
    for (a, b), M in zip(pk["edges"], obs):
        div[b] = madd(div[b], M)
        div[a] = msub(div[a], M)
    return div


def quotient_upper(pk, pot, splits, space):
    res = residuals(pk, pot)
    if space == "trace_zero":
        for v, a in enumerate(pot):
            if trace(mat(a)) != G():
                raise Refusal(f"potential at vertex {v} is outside the trace-zero repairs")
    if len(splits) != len(res):
        raise Refusal("one split per edge")
    total = F(0)
    for e, ((P, N), r) in enumerate(zip(splits, res)):
        P, N = mat(P), mat(N)
        if not (is_psd(P) and is_psd(N)):
            raise Refusal(f"split on edge {e} is not PSD")
        if msub(P, N) != r:
            raise Refusal(f"split on edge {e} does not reproduce the residual")
        total += pk["w"][e] * (trace(P).re + trace(N).re) / 2
    return total


def quotient_lower(pk, obs, centres, space):
    obs = [mat(M) for M in obs]
    if len(obs) != len(pk["edges"]) or len(centres) != len(obs):
        raise Refusal("one observable and one centre per edge")
    n = pk["n"]
    for e, (M, c) in enumerate(zip(obs, centres)):
        if require_hermitian(M) != n:
            raise Refusal(f"observable on edge {e} has the wrong size")
        if space == "all_hermitian" and c != 0:
            raise Refusal(f"all-Hermitian repairs admit only zero centres (edge {e})")
        if not within_ball(M, c, pk["w"][e] / 2):
            raise Refusal(f"observable on edge {e} leaves its ball")
    for v, D in enumerate(divergence(pk, obs)):
        scalar = all(D[i][j] == (D[0][0] if i == j else G()) for i in range(n) for j in range(n))
        ok = scalar if space == "trace_zero" else D == zeros(n, n)
        if not ok:
            raise Refusal(f"divergence at vertex {v} is not admissible")
    return sum((rtrace(M, d) for M, d in zip(obs, pk["d"])), F(0))


def certify(pk, primal, dual, space):
    up = quotient_upper(pk, primal[0], primal[1], space)
    lo = quotient_lower(pk, dual[0], dual[1], space)
    if up != lo:
        raise Refusal(f"upper and lower bounds differ: ({up}, {lo})")
    return up


def diag_split(m):
    return (diag([max(m[i][i].re, F(0)) for i in range(len(m))]),
            diag([max(-m[i][i].re, F(0)) for i in range(len(m))]))


def cycle_certificates(pk, walk, scert):
    """Builder on a graph that is one simple cycle: walk = [(edge, +-1)] from vertex 0.
    Potentials accumulated along the walk leave sigma* S on the lightest edge, split by the
    Jordan parts; the dual is the constant circulation sigma_k (w*/2) sign(S)."""
    ne = len(pk["edges"])
    if len(walk) != ne or pk["nv"] != ne or sorted(e for e, _ in walk) != list(range(ne)):
        raise Refusal("the walk is not one simple cycle through every edge")
    order, cur = [], 0
    for e, sgn in walk:
        a, b = pk["edges"][e]
        if (sgn == 1 and a != cur) or (sgn == -1 and b != cur) or sgn not in (1, -1):
            raise Refusal("the walk is not one simple cycle through every edge")
        order.append(cur)
        cur = b if sgn == 1 else a
    if cur != 0 or len(set(order)) != ne:
        raise Refusal("the walk is not one simple cycle through every edge")
    n = pk["n"]
    sdef = [scale(sg, pk["d"][e]) for e, sg in walk]
    S = zeros(n, n)
    for m in sdef:
        S = madd(S, m)
    if msub(scert["plus"], scert["minus"]) != S:
        raise Refusal("the sign certificate is not for the oriented cycle sum")
    light = min(range(ne), key=lambda k: pk["w"][walk[k][0]])
    wst = pk["w"][walk[light][0]]
    pot = [zeros(n, n) for _ in range(pk["nv"])]
    for j in range(1, ne):
        k = (light + j) % ne
        pot[order[(k + 1) % ne]] = madd(pot[order[k]], sdef[k])
    splits = [(zeros(n, n), zeros(n, n)) for _ in range(ne)]
    e0, s0 = walk[light]
    splits[e0] = (scert["plus"], scert["minus"]) if s0 == 1 else (scert["minus"], scert["plus"])
    obs = [None] * ne
    for e, sg in walk:
        obs[e] = scale(sg * wst / 2, scert["sign"])
    return (pot, splits), (obs, [F(0)] * ne)


K23_EDGES = [(0, 2), (0, 3), (0, 4), (2, 1), (3, 1), (4, 1)]


def k23(first_legs, dim):
    return make_packet(5, K23_EDGES, [1] * 6, dim, list(first_legs) + [zeros(dim, dim)] * 3)


def k23_qutrit():
    return k23([dm([2, -1, -1]), dm([-1, 2, -1]), dm([-1, -1, 2])], 3)


# ---------------------------------------------------------------- cases
def _valid_cases():
    Y = mat(PY)
    Z = mat(PZ)

    def trace_norm_examples():
        c = sign_from_spectrum(Y, [-1, 1])
        _expect(c["norm"] == 2 and c["W"] == Y, "||Y||_1 = 2, sign(Y) = Y")
        _expect(c["P"] == scale(F(1, 2), madd(ident(2), Y)), "P = (I + Y)/2")
        c3 = sign_from_spectrum(rm([[1, 1, 0], [1, 1, 0], [0, 0, -1]]), [2, 0, -1])
        _expect(c3["norm"] == 3, "[[1,1,0],[1,1,0],[0,0,-1]] has norm 3")
        c6 = sign_from_spectrum(dm([3, -1, 2]), [3, -1, 2])
        _expect(c6["norm"] == 6 and c6["W"] == dm([1, -1, 1]), "diag")
        k = sign_from_spectrum(rm([[1, 1], [1, 1]]), [0, 2])
        _expect(k["norm"] == 2 and k["W"] == scale(F(1, 2), rm([[1, 1], [1, 1]])) and
                k["N"] == zeros(2, 2), "kernel: W vanishes")
        ks = sign_certificate_from_spectrum(rm([[1, 1], [1, 1]]), [0, 2])
        _expect(ks["sign"] == ident(2) and ks["norm"] == 2, "kernel: S = I")
        sp = sign_certificate_from_spectrum(rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]]), [3, -1, -2])
        _expect(sp["sign"] == rm([[0, 1, 0], [1, 0, 0], [0, 0, -1]]) and sp["norm"] == 6, "S")
        _expect(sp["plus"] == rm([[3, 3, 0], [3, 3, 0], [0, 0, 0]], 2) and
                sp["minus"] == rm([[1, -1, 0], [-1, 1, 0], [0, 0, 4]], 2), "Jordan parts")
        _expect(mmul(sp["plus"], sp["minus"]) == zeros(3, 3), "Jordan parts are orthogonal")
        pw = [trace(_power(sp["abs"], p)).re for p in (1, 2, 3)]
        _expect(pw == [6, 14, 36], str(pw))
        return "||Y||_1 = 2; [[1,1,0],[1,1,0],[0,0,-1]] -> 3; sign of [[1,2,0],[2,1,0],[0,0,-2]], Schatten 6, 14, 36"

    def helstrom_examples():
        out = []
        for r0, r1, spec, succ in (
                (rm([[7, 2], [2, 3]], 10), rm([[4, -2], [-2, 6]], 10), [F(1, 2), F(-1, 2)], F(3, 4)),
                (dm([999, 1], 1000), dm([1, 999], 1000), [F(499, 500), F(-499, 500)], F(999, 1000)),
                (dm([1, 0]), dm([0, 1]), [1, -1], F(1)),
                (dm([1, 1], 2), dm([1, 1], 2), [0], F(1, 2))):
            c = sign_from_spectrum(msub(r0, r1), spec)
            E = scale(F(1, 2), madd(ident(2), c["W"]))
            _expect(helstrom(r0, r1, E) == succ, f"Helstrom {succ}")
            out.append(str(succ))
        r0, r1 = rm([[7, 2], [2, 3]], 10), rm([[4, -2], [-2, 6]], 10)
        _expect(msub(mmul(r0, r1), mmul(r1, r0)) == rm([[0, -4], [4, 0]], 100), "non-commuting")
        _expect(sign_from_spectrum(msub(r0, r1), [F(1, 2), F(-1, 2)])["W"] ==
                rm([[3, 4], [4, -3]], 5), "W")
        rho = rm([[1, 1, 0], [1, 1, 0], [0, 0, 1]], 3)
        sig = scale(F(1, 3), ident(3))
        c = sign_certificate_from_spectrum(msub(rho, sig), [F(1, 3), 0, F(-1, 3)])
        _expect(c["norm"] == F(2, 3) and c["helstrom"] == rm([[1, 1, 0], [1, 1, 0], [0, 0, 2]], 2), "q3")
        best = helstrom(rho, sig, c["helstrom"])
        _expect(best == F(2, 3), "qutrit 2/3")
        effects = [unit(3, 0, 0), scale(F(1, 2), ident(3)), rm([[1, 1, 0], [1, 1, 0], [0, 0, 0]], 2),
                   rm([[1, -1, 0], [-1, 1, 0], [0, 0, 0]], 2), rm([[1, 0, 1], [0, 0, 0], [1, 0, 1]], 2)]
        effects += [dm([a, b, cc], 2) for a, b, cc in product(range(3), repeat=3)]
        _expect(all(helstrom(rho, sig, e) <= best for e in effects), "Helstrom optimal on 32 effects")
        return "Helstrom success " + ", ".join(out) + "; qutrit 2/3 beats 32 effects"

    def dual_ball():
        m = rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]])
        val, X = dual_ball_value(m, [1, 1, 0], [0, 0, 1])
        _expect(val == 5 and X == rm([[1, 1, 0], [1, 1, 0], [0, 0, -2]], 2), "diameter 5")
        _expect(self_signed_norm(X, dm([1, 1, -1])) == 2 and rtrace(m, X) == 5, "attained")
        _expect(within_ball(m, 0, 3) and not within_ball(m, 0, F(5, 2)), "||M||_op = 3, 2||M|| = 6 > 5")
        flip = rm([[0, 1, 0], [1, 0, 0], [0, 0, 0]])
        _expect(self_signed_norm(flip, rm([[0, 1, 0], [1, 0, 0], [0, 0, 1]])) == 2 and
                rtrace(m, flip) == 4, "flip pairs to 4")
        _expect(dual_ball_value(madd(m, scale(7, ident(3))), [1, 1, 0], [0, 0, 1])[0] == 5, "shift")
        _expect(dual_ball_value(dm([1, 0]), [1, 0], [0, 1])[0] == 1, "projector")
        _expect(dual_ball_value(ident(2), [1, 0], [0, 1]) == (0, zeros(2, 2)), "identity")
        return "trace-zero dual norm of [[1,2,0],[2,1,0],[0,0,-2]] is the diameter 5, not 2||M||_op = 6"

    def sum_zero():
        grid = [[F(c, 2) for c in g] for g in product((-1, 0, 1), repeat=4)]
        checked = 0
        for x in product(range(-2, 3), repeat=4):
            if sum(x) != 0:
                continue
            checked += 1
            m, plan = nw_plan(list(x))
            val = verify_plan(list(x), m, plan)
            _expect(val == sum(abs(v) for v in x) / F(2), "value ||x||_1/2")
            for g in grid:
                pr = sum(a * b for a, b in zip(g, x))
                _expect(plan_pairing(plan, g) == pr and pr <= val, "plan bound")
        _expect(checked == 85, str(checked))
        _expect(nw_plan([2, -1, -1, 0])[1] == [(0, 1, 1), (0, 2, 1)], "NW plan")
        return "85 sum-zero x in {-2..2}^4: sign(x)/2 attains ||x||_1/2, NW plans bound all 81 grid m"

    def polar_surds():
        x = rm([[5, 3], [3, -5]], 10)
        _expect(half_trace_norm_2x2(x) == (F(1, 10), 34), "sqrt(34)/10")
        J = depolarizing_choi(2, F(3, 10))
        _expect(half_trace_norm_2x2(apply_choi(J, 2, 2, x)) == (F(7, 100), 34), "7 sqrt(34)/100")
        out = msub(apply_choi(J, 2, 2, dm([1, 0])), apply_choi(J, 2, 2, dm([0, 1])))
        _expect(out == scale(F(7, 10), Z) and verify_sign_cert(out, Z)["norm"] == F(7, 5), "1 -> 7/10")
        pauli = unit_kraus(2, 2, [scale(F(2, 3), ident(2)), scale(F(2, 3), mat(PX)), scale(F(1, 3), Z)])
        _expect(half_trace_norm_2x2(apply(pauli, x)) == (F(1, 90), 466), "sqrt(466)/90")
        for r, s, c, rad in ((rm([[8, 2], [2, 2]], 10), rm([[3, -1], [-1, 7]], 10), F(1, 5), 34),
                             (rm([[9, 1], [1, 1]], 10), rm([[2, 0], [0, 8]], 10), F(1), 2),
                             (rm([[7, 1], [1, 3]], 10), rm([[1, 0], [0, 9]], 10), F(1, 5), 37)):
            _expect(_ck.admit_density(r) and _ck.admit_density(s), "states")
            h = half_trace_norm_2x2(msub(r, s))
            _expect((2 * h[0], h[1]) == (c, rad), f"||X||_1 = {c} sqrt({rad})")
        return "surds: sqrt(34)/10 -> 7 sqrt(34)/100 (dep 3/10), -> sqrt(466)/90 (Pauli); 1 -> 7/10"

    def depolarizing_scaling():
        for d, adm, exc in ((2, [0, F(3, 10), 1, F(4, 3)], [F(-1, 10), F(3, 2)]),
                            (3, [F(1, 2), F(9, 8)], [F(5, 4)])):
            for p in exc:
                try:
                    admit_choi(depolarizing_choi(d, p), d, d)
                except Refusal:
                    continue
                raise AssertionError(f"dep({d}, {p}) admitted")
            for p in adm:
                J = depolarizing_choi(d, p)
                admit_choi(J, d, d)
                for g in gell_mann(d):
                    _expect(apply_choi(J, d, d, g) == scale(1 - _rat(p), g), "scales by 1 - p")
        return "depolarizing scales every Gell-Mann shape by 1 - p (d = 2: p <= 4/3; d = 3: p <= 9/8)"

    def heisenberg():
        damping = unit_kraus(2, 2, [dm([5, 3], 5), rm([[0, 4], [0, 0]], 5)])
        pauli = unit_kraus(2, 2, [scale(F(2, 3), ident(2)), scale(F(2, 3), mat(PX)), scale(F(1, 3), Z)])
        iso = unit_kraus(2, 3, [mat([[1, 0], [0, F(3, 5)], [0, G(0, F(4, 5))]])])
        refl = mat([[1, 0, 0], [0, F(7, 25), G(0, F(24, 25))], [0, G(0, F(-24, 25)), F(-7, 25)]])
        got = [verify_heisenberg(damping, Z, Z, Z), verify_heisenberg(pauli, Z, Z, Z),
               verify_heisenberg(iso, Z, refl, Z)]
        _expect([g[0] for g in got] == [F(18, 25), F(2, 9), 2] and all(g[1] == 2 for g in got), str(got))
        J = depolarizing_choi(2, F(1, 3))
        after = verify_sign_cert(apply_choi(J, 2, 2, Z), Z)["norm"]
        _expect(after == F(4, 3), "strict contraction 2 -> 4/3")
        return "Heisenberg certificates: ||Lambda Z||_1 = 18/25, 2/9, 2 <= ||Z||_1 = 2"

    def transport():
        R = rm([[3, -4], [4, 3]], 5)
        zc = self_signed(Z)
        rot = self_signed(mmul(mmul(R, Z), adj(R)))
        _expect(msub(rot["plus"], rot["minus"]) == rm([[-7, 24], [24, 7]], 25), "R Z R^T")
        half = verify_sign_cert(scale(F(1, 2), Z), Z)
        zero = verify_sign_cert(zeros(2, 2), ident(2))
        spread = verify_sign_cert(dm([2, -1, -1], 2), dm([1, -1, -1]))
        pair = verify_sign_cert(dm([1, -1, 0]), dm([1, -1, 1]))
        tilted = sign_certificate_from_spectrum(rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]], 3),
                                                [1, F(-1, 3), F(-2, 3)])
        flat = verify_sign_cert(dm([1, 1, -1, -1], 2), dm([1, 1, -1, -1]))
        sharp = verify_sign_cert(dm([1, -1, 0, 0]), dm([1, -1, 1, 1]))
        yc = verify_sign_cert(Y, Y)
        third = verify_sign_cert(dm([1, -1], 3), dm([1, -1]))
        for a, b in ((zc, rot), (rot, zc), (zc, half), (zc, zero), (spread, pair), (pair, spread),
                     (tilted, pair), (pair, tilted), (flat, sharp), (yc, third)):
            difference_transport(a, b)
        _expect(spread["norm"] == pair["norm"] == tilted["norm"] == 2, "equal norms")
        _expect(trace(_power(spread["abs"], 2)).re == F(3, 2) and trace(_power(pair["abs"], 2)).re == 2,
                "Hilbert-Schmidt grows 3/2 -> 2 at equal trace norm")
        _expect(within_ball(dm([1, 1, -1, -1], 2), 0, F(1, 2)) and
                not within_ball(dm([1, -1, 0, 0]), 0, F(1, 2)), "operator norm grows")
        emb, ret = embedding_pair(2, 4)
        for i in range(2):
            for j in range(2):
                _expect(apply(ret, apply(emb, unit(2, i, j))) == unit(2, i, j), "left inverse")
        _expect(apply(ret, unit(4, 3, 3)) == unit(2, 0, 0), "discard to |0><0|")
        x = rm([[3, 4], [4, -3]], 5)
        big = apply(emb, x)
        bs = [r[:] for r in big]
        bs[2][2] = bs[3][3] = G(1)
        _expect(verify_sign_cert(big, bs)["norm"] == self_signed(x)["norm"] == 2, "embedding keeps norm")
        return "10 transports (qubit, qutrit, four-level, Y -> diag(1,-1)/3) admitted as CPTP and replayed; embedding 2 -> 4 keeps ||.||_1"

    def bloch_maps():
        k0, k1 = dm([5, 3], 5), rm([[0, 4], [0, 0]], 5)
        T, t, ch = bloch_map_from_kraus([k0, k1])
        _expect(T == [[F(3, 5), 0, 0], [0, F(3, 5), 0], [0, 0, F(9, 25)]] and t == [0, 0, F(16, 25)], "AD")
        _expect(affine_choi(T, t) == choi(ch), "affine Choi equals the Kraus Choi")
        _expect(bapply(T, t, [0, 0, -1]) == [0, 0, F(7, 25)], "AD image")
        T2 = [[sum(T[i][k] * T[k][j] for k in range(3)) for j in range(3)] for i in range(3)]
        t2 = bapply(T, t, t)
        _expect(T2 == [[F(9, 25), 0, 0], [0, F(9, 25), 0], [0, 0, F(81, 625)]] and
                t2 == [0, 0, 1 - F(81, 625)], "AD o AD = AD(9/25)")
        dep = lambda l: ([[l if i == j else 0 for j in range(3)] for i in range(3)], [0, 0, 0])  # noqa: E731
        _expect(grank(affine_choi(*dep(F(1)))) == 1 and bloch_is_cp(*dep(F(-1, 3))), "dep corners")
        _expect(not bloch_is_cp(*dep(F(-1, 3) - F(1, 2 ** 128))) and not bloch_is_cp(*dep(F(4, 3))), "beyond")
        _expect(not fujiwara_algoet([0, 0, 3]), "FA (0,0,3)")
        grid = [F(k, 3) for k in range(-3, 4)]
        agree = 0
        for l in product(grid, repeat=3):
            Td = [[l[i] if i == j else 0 for j in range(3)] for i in range(3)]
            _expect(fujiwara_algoet(l) == bloch_is_cp(Td, [0, 0, 0]), f"FA vs Choi at {l}")
            agree += 1
        for c in ([1, 1, 1], [1, -1, -1], [F(-1, 3)] * 3):
            _expect(fujiwara_algoet(c) and bloch_is_cp(*([[c[i] if i == j else 0 for j in range(3)]
                                                         for i in range(3)], [0, 0, 0])), str(c))
        return f"AD(3/5) Bloch map and Choi agree; Fujiwara-Algoet equals the Choi test on {agree} diagonal maps"

    def contraction_geometry():
        p0, p1 = dm([1, 0]), dm([0, 1])
        T, t, _ = bloch_map_from_kraus([p0, p1])
        _expect(T == [[0, 0, 0], [0, 0, 0], [0, 0, 1]] and is_psd(mat(gram_defect(T))) and
                not is_pd(mat(gram_defect(T))) and rank3(T) == 1, "dephasing: norm one, rank one")
        _expect((1 + sum(v * v for v in bapply(T, t, [1, 0, 0]))) / 2 == F(1, 2), "purity 1/2")
        T, _, _ = bloch_map_from_kraus([rm([[3, 0], [4, 0]], 5), rm([[0, 4], [0, -3]], 5)])
        _expect(T == [[0, 0, F(24, 25)], [0, 0, 0], [0, 0, F(-7, 25)]] and not is_pd(mat(gram_defect(T))), "m&p")
        T, _, _ = bloch_map_from_kraus([rm([[9, 0], [12, 0]], 25), rm([[20, 0], [0, 0]], 25),
                                        rm([[0, 12], [0, -9]], 25), rm([[0, 0], [0, 20]], 25)])
        _expect(T == [[0, 0, F(216, 625)], [0, 0, 0], [0, 0, F(337, 625)]] and
                is_pd(mat(gram_defect(T))) and rank3(T) == 1, "noisy strict")
        T, t, _ = bloch_map_from_kraus([p0, unit(2, 0, 1)])
        r = [F(1, 10), 0, 0]
        img = bapply(T, t, r)
        _expect(rank3(T) == 0 and t == [0, 0, 1] and sum(v * v for v in img) / sum(v * v for v in r) == 100,
                "replacement: affine ratio 100")
        T, t, _ = bloch_map_from_kraus([dm([5, 4], 5), rm([[0, 3], [0, 0]], 5)])
        _expect(T == [[F(4, 5), 0, 0], [0, F(4, 5), 0], [0, 0, F(16, 25)]] and t == [0, 0, F(9, 25)] and
                is_pd(mat(gram_defect(T))) and rank3(T) == 3, "AD 9/25")
        T, _, _ = bloch_map_from_kraus([rm([[3, -4], [4, 3]], 5)])
        _expect(T == [[F(-7, 25), 0, F(24, 25)], [0, 1, 0], [F(-24, 25), 0, F(-7, 25)]] and
                is_psd(mat(gram_defect(T))) and not is_pd(mat(gram_defect(T))), "rotation isometry")
        return "Bloch contraction does not characterise dissipation (dephasing, measure-prepare at norm one)"

    def noisy_history():
        rz, rx = rot_z(F(-7, 25), F(24, 25)), rot_x(F(-7, 25), F(24, 25))
        _expect(is_rot(rz) and is_rot(rx), "rotations")
        r, s = [F(1, 2), F(1, 3), F(1, 6)], [F(-1, 5), F(2, 5), F(3, 5)]
        hist = [(F(1, 10), rz), (F(1, 5), rx), (F(1, 20), rz)]
        a, b = r, s
        fac = F(1)
        for p, R in hist:
            a, b = bloch_step(p, R, a), bloch_step(p, R, b)
            fac *= (1 - p) ** 2
        _expect(sq_dist(a, b) == fac * sq_dist(r, s) and fac == (F(9, 10) * F(4, 5) * F(19, 20)) ** 2, "decay")
        a, b = r, s
        for _ in range(5):
            a, b = bloch_step(F(1, 10), rz, a), bloch_step(F(1, 10), rz, b)
        _expect(sq_dist(a, b) == F(81, 100) ** 5 * sq_dist(r, s), "uniform")
        u1, u2 = unitary_about("z", F(3, 5), F(4, 5)), unitary_about("x", F(3, 5), F(4, 5))
        v, rho = r, bloch_matrix(r)
        for U, R in ((u1, rz), (u2, rx), (u1, rz)):
            rho = matrix_step(F(1, 7), U, rho)
            v = bloch_step(F(1, 7), R, v)
            _expect(bloch_of_matrix(rho) == v, "matrix level = Bloch level")
        for w in ([1, 2, 3], [F(1, 2), 0, F(-3, 5)], [0, 0, 0]):
            _expect(mmul(pauli_part(w), pauli_part(w)) == scale(sum(x * x for x in w), ident(2)), "(v.s)^2")
        # trace norm of a Bloch difference with rational length: sign certificate B(v)/|v|
        rr, ss = [F(3, 5), 0, 0], [0, 0, F(-4, 5)]
        vv = [x - y for x, y in zip(rr, ss)]
        X = msub(bloch_matrix(rr), bloch_matrix(ss))
        _expect(verify_sign_cert(X, pauli_part(vv))["norm"] == 1 and sum(x * x for x in vv) == 1, "|r-s| = 1")
        for p in (F(1, 10), F(1, 2), F(1, 1000)):
            for t in range(40):
                _expect((1 - p) ** t * (1 + p * t) <= 1, "decay_le_inv")
        tt = depth_until_below(F(1, 10), F(1, 1000), 100000)
        _expect(tt == 66 and F(9, 10) ** 66 <= F(1, 1000) < F(9, 10) ** 65, "depth 66")
        return "rational histories: sqDist x prod (1-p_i)^2; matrix and Bloch steps agree; depth 66 for (1/10, 1/1000)"

    def quotient_k23():
        pk = k23_qutrit()
        z3 = zeros(3, 3)
        no_rep = ([z3] * 5, [diag_split(d) for d in pk["d"]])
        legs = [scale(F(1, 3), pk["d"][k]) for k in range(3)]
        unc = (legs + legs, [F(1, 6)] * 6)
        _expect(all(D == z3 for D in divergence(pk, unc[0])), "uncentred dual divergence-free")
        _expect(certify(pk, no_rep, unc, "trace_zero") == 6, "trace-zero 6")
        m1 = scale(-1, ident(3))
        herm_pot = [z3, m1, m1, m1, m1]
        herm = (herm_pot, [diag_split(r) for r in residuals(pk, herm_pot)])
        src = [dm([2, -1, -1], 4), dm([-1, 2, -1], 4), dm([-1, -1, 2], 4)]
        src_dual = (src + src, [0] * 6)
        _expect(certify(pk, herm, src_dual, "all_hermitian") == F(9, 2), "all-Hermitian 9/2")
        cen = [msub(m, scale(F(1, 6), ident(3))) for m in legs]
        _expect(quotient_lower(pk, cen + cen, [0] * 6, "trace_zero") == 6 and
                divergence(pk, cen + cen)[0] == scale(F(1, 2), ident(3)), "centred: scalar divergence")
        cs = [dm([1, -1, 0], 2), dm([0, 1, -1], 2), dm([-1, 0, 1], 2)]
        _expect(certify(pk, herm, (cs + cs, [0] * 6), "all_hermitian") == F(9, 2), "centred source 9/2")
        q = k23([Z, scale(2, Z), scale(-3, Z)], 2)
        z2 = zeros(2, 2)
        qpot = [z2, Z, Z, Z, Z]
        qprim = (qpot, [diag_split(r) for r in residuals(q, qpot)])
        qd = [z2, scale(F(1, 2), Z), scale(F(-1, 2), Z)]
        _expect(certify(q, qprim, (qd + qd, [0] * 6), "trace_zero") == 5 and
                certify(q, qprim, (qd + qd, [0] * 6), "all_hermitian") == 5, "qubit K23: both 5")
        beta = [rm([[0, 1, 0], [1, 0, 0], [0, 0, 0]]), mat([[1, I, 0], [-I, -1, 0], [0, 0, 0]]),
                rm([[0, 0, 1], [0, 0, 0], [1, 0, 0]]), dm([1, 1, -2]), z3]
        shifted = make_packet(5, K23_EDGES, [1] * 6, 3, residuals(pk, [scale(-1, b) for b in beta]))
        moved = ([madd(a, b) for a, b in zip(no_rep[0], beta)], no_rep[1])
        _expect(residuals(shifted, moved[0]) == residuals(pk, no_rep[0]) and
                certify(shifted, moved, unc, "trace_zero") == 6, "class invariant under a non-diagonal shift")
        db = [dm([1, -1, 0]), dm([0, 1, -1]), z3, z3, dm([-2, 1, 1])]
        dshift = make_packet(5, K23_EDGES, [1] * 6, 3, residuals(pk, [scale(-1, b) for b in db]))
        raw = quotient_upper(dshift, [z3] * 5, [diag_split(d) for d in dshift["d"]], "trace_zero")
        _expect(raw == 12 and certify(dshift, ([madd(a, b) for a, b in zip(no_rep[0], db)], no_rep[1]),
                                      unc, "trace_zero") == 6, "raw mass 12, class value 6")
        return "K_{2,3} qutrit: trace-zero quotient 6, all-Hermitian 9/2, centred divergence-free duals reach 9/2; qubit K_{2,3}: 5 and 5"

    def quotient_cycles():
        pk = make_packet(4, [(0, 1), (2, 1), (2, 3), (0, 3)], [3, F(1, 2), 2, 5], 3,
                         [dm([1, -1, 0]), dm([0, -1, 1]), rm([[0, 2, 0], [2, 0, 0], [0, 0, 0]]), dm([0, -1, 1])])
        walk = [(0, 1), (1, -1), (2, 1), (3, -1)]
        sc = sign_certificate_from_spectrum(rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]]), [3, -1, -2])
        prim, dual = cycle_certificates(pk, walk, sc)
        res = residuals(pk, prim[0])
        _expect(res[1] == scale(-1, rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]])) and
                all(res[e] == zeros(3, 3) for e in (0, 2, 3)), "class on the lightest edge")
        _expect(certify(pk, prim, dual, "trace_zero") == F(3, 2) == certify(pk, prim, dual, "all_hermitian"), "3/2")
        tri = make_packet(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], 2, [Z, zeros(2, 2), zeros(2, 2)])
        p2, d2 = cycle_certificates(tri, [(0, 1), (1, 1), (2, 1)], self_signed(Z))
        _expect(certify(tri, p2, d2, "trace_zero") == 1 and all(m == scale(F(1, 2), Z) for m in d2[0]), "1")
        deg = make_packet(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], 4,
                          [dm([1, 1, -1, -1]), zeros(4, 4), zeros(4, 4)])
        full = verify_sign_cert(dm([1, 1, -1, -1]), dm([1, 1, -1, -1]))
        p3, d3 = cycle_certificates(deg, [(0, 1), (1, 1), (2, 1)], full)
        _expect(certify(deg, p3, d3, "trace_zero") == 2, "degenerate 2")
        return "cycle certificates: w* ||S||_1 / 2 = 3/2 on the weighted 4-cycle, 1 on the qubit triangle, 2 degenerate"

    return [("trace_norm_examples", trace_norm_examples), ("helstrom_examples", helstrom_examples),
            ("dual_ball_spectral_diameter", dual_ball), ("sum_zero_transport_plans", sum_zero),
            ("qubit_polar_surds", polar_surds), ("depolarizing_scaling", depolarizing_scaling),
            ("heisenberg_contraction", heisenberg), ("difference_transport", transport),
            ("bloch_map_fujiwara_algoet", bloch_maps), ("bloch_contraction_geometry", contraction_geometry),
            ("rational_noisy_history", noisy_history), ("quotient_k23_gap", quotient_k23),
            ("quotient_cycle_certificates", quotient_cycles)]


def _power(a, p):
    out = ident(len(a))
    for _ in range(p):
        out = mmul(out, a)
    return out


def self_signed_norm(X, S):
    return verify_sign_cert(X, S)["norm"]


def _refusal_cases():
    Y, Z = mat(PY), mat(PZ)
    h = scale(F(1, 2), ident(2))
    P, N = madd(h, scale(F(1, 2), Y)), msub(h, scale(F(1, 2), Y))
    spx = rm([[1, 2, 0], [2, 1, 0], [0, 0, -2]])
    x4 = [2, -1, -1, 0]
    m4, plan4 = nw_plan(x4)
    pk = k23_qutrit()
    z3 = zeros(3, 3)
    no_rep = ([z3] * 5, [diag_split(d) for d in pk["d"]])
    src = [dm([2, -1, -1], 4), dm([-1, 2, -1], 4), dm([-1, -1, 2], 4)]
    legs = [scale(F(1, 3), pk["d"][k]) for k in range(3)]
    m1 = scale(-1, ident(3))
    herm_pot = [z3, m1, m1, m1, m1]
    edge = make_packet(2, [(0, 1)], [1], 2, [Z])
    cyc = make_packet(4, [(0, 1), (2, 1), (2, 3), (0, 3)], [3, F(1, 2), 2, 5], 3,
                      [dm([1, -1, 0]), dm([0, -1, 1]), rm([[0, 2, 0], [2, 0, 0], [0, 0, 0]]), dm([0, -1, 1])])
    sc = sign_certificate_from_spectrum(spx, [3, -1, -2])
    damping = unit_kraus(2, 2, [dm([5, 3], 5), rm([[0, 4], [0, 0]], 5)])
    tri = make_packet(3, [(0, 1), (1, 2), (2, 0)], [1, 1, 1], 4, [dm([1, 1, -1, -1]), zeros(4, 4), zeros(4, 4)])
    full = verify_sign_cert(dm([1, 1, -1, -1]), dm([1, 1, -1, -1]))
    tprim, _ = cycle_certificates(tri, [(0, 1), (1, 1), (2, 1)], full)
    weak = scale(F(1, 2), msub(unit(4, 0, 0), unit(4, 3, 3)))
    return [
        ("refusal:float_entry", lambda: mat([[0.5, 0], [0, 0.5]])),
        ("refusal:witness_outside_ball", lambda: verify_trace_norm_cert(Y, P, N, scale(2, Y))),
        ("refusal:witness_zero_gap", lambda: verify_trace_norm_cert(Y, P, N, zeros(2, 2))),
        ("refusal:loose_primal_gap", lambda: verify_trace_norm_cert(Y, madd(Y, ident(2)), ident(2), Y)),
        ("refusal:positive_part_not_psd", lambda: verify_trace_norm_cert(Y, Y, zeros(2, 2), Y)),
        ("refusal:split_mismatch", lambda: verify_trace_norm_cert(Y, P, ident(2), Y)),
        ("refusal:operand_size", lambda: verify_trace_norm_cert(Y, zeros(3, 3), N, Y)),
        ("refusal:incomplete_spectrum", lambda: sign_from_spectrum(Y, [1])),
        ("refusal:irrational_spectrum", lambda: sign_from_spectrum(rm([[1, 1], [1, 0]]), [1, 0])),
        ("refusal:not_an_eigenvalue", lambda: sign_certificate_from_spectrum(spx, [3, -1, -2, 7])),
        ("refusal:sign_not_hermitian", lambda: verify_sign_cert(spx, rm([[0, 1, 0], [-1, 0, 0], [0, 0, 1]]))),
        ("refusal:sign_not_involution", lambda: verify_sign_cert(spx, dm([2, 1, -1]))),
        ("refusal:sign_not_commuting", lambda: verify_sign_cert(spx, dm([1, -1, -1]))),
        ("refusal:sign_not_aligned", lambda: verify_sign_cert(spx, ident(3))),
        ("refusal:not_extreme", lambda: dual_ball_value(spx, [1, 1, 0], [1, -1, 0])),
        ("refusal:not_eigenvector", lambda: dual_ball_value(spx, [1, 0, 0], [0, 0, 1])),
        ("refusal:nonzero_sum", lambda: nw_plan([1, 1])),
        ("refusal:plan_marginal", lambda: verify_plan(x4, m4, [(0, 1, 2), (0, 2, 1)])),
        ("refusal:plan_negative", lambda: verify_plan(x4, m4, plan4 + [(1, 3, -1)])),
        ("refusal:plan_index", lambda: plan_pairing(plan4, [])),
        ("refusal:maximizer_spread", lambda: verify_plan(x4, [1] + m4[1:], plan4)),
        ("refusal:surd_not_trace_zero", lambda: half_trace_norm_2x2(dm([1, 0]))),
        ("refusal:surd_not_qubit", lambda: half_trace_norm_2x2(dm([1, 0, -1]))),
        ("refusal:heisenberg_forged_witness", lambda: verify_heisenberg(damping, Z, scale(2, Z), Z)),
        ("refusal:heisenberg_wrong_witness", lambda: verify_heisenberg(damping, Z, mat(PX), Z)),
        ("refusal:transport_expanding", lambda: difference_transport(
            verify_sign_cert(scale(F(1, 2), Z), Z), self_signed(Z))),
        ("refusal:transport_zero_source", lambda: difference_transport(
            verify_sign_cert(zeros(2, 2), ident(2)), self_signed(Z))),
        ("refusal:transport_not_trace_zero", lambda: difference_transport(self_signed(ident(2)), self_signed(Z))),
        ("refusal:transport_dimension", lambda: difference_transport(
            self_signed(Z), verify_sign_cert(dm([1, -1, 0]), dm([1, -1, 1])))),
        ("refusal:embedding_order", lambda: embedding_pair(3, 2)),
        ("refusal:bloch_empty", lambda: bloch_map_from_kraus([])),
        ("refusal:bloch_not_qubit", lambda: bloch_map_from_kraus([ident(3)])),
        ("refusal:bloch_not_tp", lambda: bloch_map_from_kraus([scale(2, ident(2))])),
        ("refusal:bloch_not_tp_projector", lambda: bloch_map_from_kraus([dm([1, 0])])),
        ("refusal:affine_not_cp", lambda: admit_affine([[F(4, 3), 0, 0], [0, F(4, 3), 0], [0, 0, F(4, 3)]],
                                                       [0, 0, 0])),
        ("refusal:not_a_rotation", lambda: bloch_step(F(1, 2), [[2, 0, 0], [0, 1, 0], [0, 0, 1]], [1, 0, 0])),
        ("refusal:rotation_not_unit", lambda: rot_z(F(3, 5), F(3, 5))),
        ("refusal:unitary_axis_y", lambda: unitary_about("y", F(3, 5), F(4, 5))),
        ("refusal:depth_bad_input", lambda: depth_until_below(1, F(1, 2), 5)),
        ("refusal:defect_dimension_one", lambda: make_packet(2, [(0, 1)], [1], 1, [dm([0])])),
        ("refusal:defect_not_trace_zero", lambda: make_packet(2, [(0, 1)], [1], 2, [dm([1, 0])])),
        ("refusal:potential_not_trace_zero", lambda: quotient_upper(
            pk, herm_pot, [diag_split(r) for r in residuals(pk, herm_pot)], "trace_zero")),
        ("refusal:centre_for_all_hermitian", lambda: quotient_lower(pk, legs + legs, [F(1, 6)] * 6,
                                                                    "all_hermitian")),
        ("refusal:centred_dual_not_tight", lambda: certify(pk, no_rep, (src + src, [0] * 6), "trace_zero")),
        ("refusal:observable_outside_ball", lambda: quotient_lower(edge, [Z], [0], "trace_zero")),
        ("refusal:divergence_on_tree", lambda: quotient_lower(
            make_packet(3, [(0, 1), (1, 2)], [1, 1], 2, [Z, mat(PX)]),
            [scale(F(1, 2), Z)] * 2, [0, 0], "all_hermitian")),
        ("refusal:split_not_psd", lambda: quotient_upper(edge, [zeros(2, 2)] * 2, [(Z, zeros(2, 2))],
                                                         "trace_zero")),
        ("refusal:quotient_split_mismatch", lambda: quotient_upper(edge, [zeros(2, 2)] * 2,
                                                                   [(dm([2, 0]), dm([0, 1]))], "trace_zero")),
        ("refusal:open_walk", lambda: cycle_certificates(cyc, [(0, 1), (1, -1)], sc)),
        ("refusal:wrong_cycle_sum", lambda: cycle_certificates(
            cyc, [(0, 1), (1, -1), (2, 1), (3, -1)], verify_sign_cert(dm([1, -1, 0]), dm([1, -1, 1])))),
        ("refusal:weak_rank_two_dual", lambda: certify(tri, tprim, ([weak] * 3, [0] * 3), "trace_zero")),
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
