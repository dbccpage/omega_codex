#!/usr/bin/env python3
"""Exact check of classical population shadows of finite channels, the measure-and-prepare
lift, phase averaging as dephasing, the decoherence functional and the Gaussian preimages
of simplex points. Every figure is FINITE_COMPUTATION over exact rationals (fractions) and
Gaussian rationals (pairs of fractions); floats and bools are refused.

Sources (read-only references, reconstructed from the stated claims; nothing is copied):
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795:
  dag/derivations/12_finite_qm_structure/sources/finite_quantum_foundations_proofs.md
  (3.3 stochastic l1 contraction, 3.4 population shadow of a channel),
  dag/derivations/13_finite_qm_information/tfq_2611_qi_classical_channel_lift.md,
  dag/derivations/09_finite_hilbert/sources/qm_122_finite_hilbert_boundary_from_primitive_difference.md
  (4.1, 4.2), dag/derivations/12_finite_qm_structure/sources/qm_043_gellmann_hartle_cochain_decoherence.md.
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120, code/rust/:
  core_quantum_physics/src/population_shadow.rs, core_quantum_physics/src/phase_averaged_shadow.rs,
  core_quantum_physics/src/phase_blind_quotient.rs (gaussian_lift, rational_lift),
  tests/core_quantum_physics/channels/channels_as_stochastic_kernels.rs,
  tests/core_quantum_physics/channels/completely_positive_import_boundary.rs,
  tests/core_quantum_physics/channels/trace_norm_transport_audit.rs,
  tests/core_quantum_physics/representation/gell_mann_hartle_decoherence.rs,
  tests/core_quantum_physics/measurement_exact_laws.rs,
  tests/core_quantum_physics/superposition/superposition_as_the_quotient_fiber.rs.

Conventions. A channel is a weighted Kraus family [(w_k, A_k)] with w_k >= 0 rational and A_k
a matrix over Q(i): Phi(rho) = sum_k w_k A_k rho A_k*. It is admitted only if it is trace
preserving (sum_k w_k A_k* A_k = I, checked). Its population shadow is the column-stochastic
kernel K(j|i) = sum_k w_k |<j|A_k|i>|^2 (the transpose of the PFP row convention). The Choi
matrix is J = sum_(g,g') |g><g'| (x) Phi(|g><g'|), and K(h|g) is its diagonal entry at (g,h).

Cases (valid controls; each compares against a literal expected value):
 1. shadow_does_not_fix_channel: the Hadamard unitary channel and the completely
    depolarising channel (the source pair), and Hadamard followed by dephasing (a third
    channel with the same shadow), share K = J/2 and act differently on
    |0><0| or |+><+|; bit flip and bit flip then dephasing share the swap kernel; identity and
    dephasing share the identity kernel.
 2. shadow_is_choi_diagonal and shadow_depends_on_basis (bit flip: swap kernel in the standard
    basis, identity kernel in the Hadamard basis).
 3. composition_defect: R = [[3,-4],[4,3]]/5 then R^T is the identity channel, K(R^T)K(R) =
    [[337,288],[288,337]]/625; K_H K_H = K_H while K of H then H is I; the defect vanishes when
    the first channel is a permutation.
 4. measure_prepare_lift: for K with square entries (9/25, 16/25 | 0, 1) the Kraus operators
    sqrt(K(j|i))|j><i| are rational, trace preserving, have shadow K and Choi diag(9,16,0,25)/25,
    and erase coherence; for a general 3 x 3 kernel K the Choi-diagonal lift has a diagonal,
    exactly PSD Choi matrix (CP) with partial trace I (TP) and shadow K; the lift tensored
    with the identity on a qubit has a PSD Choi matrix and is trace preserving, while the
    signed column shear [[2,1],[-1,0]] tensored with the identity is not CP.
 5. amplitude_damping_shadow: Kraus diag(1, 3/5) and (4/5)|0><1| (decay probability 16/25)
    push the diagonal (1, -1) of Z to (9/25, -9/25), of l1 norm 18/25 <= 2.
 6. stochastic_l1_contraction_box: three 3x3 kernels on the 125 integer vectors in
    {-2..2}^3; contraction everywhere, strict somewhere exactly for the mixing kernels.
 7. phase_average_dephasing: summing D rho D* over all diagonal D with entries in {1,-1} or
    {1,i,-1,-i} equals |G|^n diag(rho) on every matrix unit for n = 1, 2, 3; the trivial
    group does not dephase; one common phase keeps the cross term 4*(2*3*4) = 96 at
    amplitudes (3, 4); the diagonal map satisfies diag(L A R) = L diag(A) R for diagonal
    L, R and Tr(diag(A) B) = Tr(A diag(B)).
 8. decoherence_functional: D_jk = Tr(C_j rho C_k*). The integer fixture C_1 = [[1,1],[0,0]],
    C_2 = [[1,0],[1,1]], rho = I gives D = [[2,1],[1,3]], local weight 5, grouped weight 7,
    residual 2 = 2 Re D_12; z* D z = Tr(A rho A*) with A = sum_j conj(z_j) C_j and not with
    sum_j z_j C_j; under C_1 + C_2 = I without sum C* C = I the diagonal sums to 3 on |1><1|;
    weakly decoherent factors (i b) compose to the real entry -b^2.
 9. simplex_preimages: (1/4, 3/4) has no preimage in Q(i)^2 (3 is not a sum of two rational
    squares), (1/3, 2/3) has a Gaussian preimage and no preimage in Q^2; the returned lifts project
    back to the point.

Refusals (adversarial controls, each must raise Refusal): a leaky Kraus family, a signed
kernel offered for a CP lift, a float entry, a phase list with a non-unit, a forged shadow,
and a forged dephasing claim for the trivial phase group.

Not checked: anything beyond these finite matrices; no claim over the reals or the complex
numbers; the continuous Haar average is not computed. Lean counterparts are in
lean4/WitnessedDifference/ShadowPhaseBlindDescent.lean.

Usage: python3 scripts/check_shadow_descent.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import itertools
import json
import math
import sys
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_RPW = ROOT / "scripts/check_relative_phase_witness.py"
_spec = importlib.util.spec_from_file_location("relative_phase_witness_for_shadow", _RPW)
_rpw = importlib.util.module_from_spec(_spec)
_spec.loader.exec_module(_rpw)
# Gaussian arithmetic on pairs, shared with check_relative_phase_witness.py.
gnorm, gadd, gmul, gconj = _rpw.gnorm, _rpw.gadd, _rpw.gmul, _rpw.gconj


class Refusal(Exception):
    """An input or a claim was rejected."""


F = Fraction
Z0, Z1, ZI = (F(0), F(0)), (F(1), F(0)), (F(0), F(1))


# ---------------------------------------------------------------- exact carriers
def _q(x):
    if type(x) is int:
        return F(x)
    if type(x) is Fraction:
        return x
    raise Refusal(f"entry {x!r} is not an exact int or Fraction")


def g(x, y=0):
    return (_q(x), _q(y))


def gm(rows):
    """A matrix over Q(i) from rows of ints, Fractions or (re, im) pairs."""
    out = []
    for row in rows:
        out.append([g(*e) if isinstance(e, tuple) else g(e) for e in row])
    return out


def dims(A):
    return len(A), len(A[0])


def mmul(A, B):
    return [[_sum(gmul(A[i][k], B[k][j]) for k in range(len(B))) for j in range(len(B[0]))]
            for i in range(len(A))]


def _sum(it):
    acc = Z0
    for z in it:
        acc = gadd(acc, z)
    return acc


def adj(A):
    return [[gconj(A[i][j]) for i in range(len(A))] for j in range(len(A[0]))]


def scale(c, A):
    return [[gmul(g(c), x) for x in row] for row in A]


def madd(A, B):
    return [[gadd(a, b) for a, b in zip(ra, rb)] for ra, rb in zip(A, B)]


def eye(n):
    return [[Z1 if i == j else Z0 for j in range(n)] for i in range(n)]


def unit(n, j, k):
    return [[Z1 if (r, c) == (j, k) else Z0 for c in range(n)] for r in range(n)]


def zeros(n, m=None):
    return [[Z0] * (m or n) for _ in range(n)]


def trace(A):
    return _sum(A[i][i] for i in range(len(A)))


def diag_part(A):
    return [[A[i][j] if i == j else Z0 for j in range(len(A))] for i in range(len(A))]


# ---------------------------------------------------------------- channels
def channel(family):
    """Admit a weighted Kraus family [(w, A)]; refuse negative weights or a leak."""
    if not family:
        raise Refusal("empty Kraus family")
    fam = [(_q(w), gm(A)) for w, A in family]
    n_in = dims(fam[0][1])[1]
    tot = zeros(n_in)
    for w, A in fam:
        if w < 0:
            raise Refusal("negative Kraus weight")
        tot = madd(tot, scale(w, mmul(adj(A), A)))
    if tot != eye(n_in):
        raise Refusal("Kraus family is not trace preserving")
    return fam


def apply(fam, rho):
    out = None
    for w, A in fam:
        t = scale(w, mmul(mmul(A, rho), adj(A)))
        out = t if out is None else madd(out, t)
    return out


def shadow(fam):
    """Column-stochastic K[j][i] = sum_k w_k |A_k[j][i]|^2."""
    m, n = dims(fam[0][1])
    return [[sum((w * gnorm(A[j][i]) for w, A in fam), F(0)) for i in range(n)] for j in range(m)]


def choi(fam):
    n = dims(fam[0][1])[1]
    m = dims(fam[0][1])[0]
    J = zeros(n * m)
    for a in range(n):
        for b in range(n):
            blk = apply(fam, unit(n, a, b))
            for x in range(m):
                for y in range(m):
                    J[a * m + x][b * m + y] = blk[x][y]
    return J


def rmul(A, B):
    return [[sum((A[i][k] * B[k][j] for k in range(len(B))), F(0)) for j in range(len(B[0]))]
            for i in range(len(A))]


def lift(K):
    """Measure-and-prepare lift of a column-stochastic K with rational square roots."""
    m, n = len(K), len(K[0])
    for row in K:
        for x in row:
            if _q(x) < 0:
                raise Refusal("signed kernel: a negative entry has no CP lift")
    for i in range(n):
        if sum((_q(K[j][i]) for j in range(m)), F(0)) != 1:
            raise Refusal("kernel column does not sum to one")
    fam = []
    for i in range(n):
        for j in range(m):
            r = _sqrt_q(_q(K[j][i]))
            if r is None:
                raise Refusal("entry is not a rational square; use the Choi-diagonal lift")
            if r:
                A = [[(r if (a, b) == (j, i) else 0) for b in range(n)] for a in range(m)]
                fam.append((1, A))
    return channel(fam)


def choi_of_map(phi, n, m):
    """Choi matrix J[(a, x), (b, y)] = phi(|a><b|)[x][y] of a linear map from n x n to m x m."""
    J = zeros(n * m)
    for a in range(n):
        for b in range(n):
            blk = phi(unit(n, a, b))
            for x in range(m):
                for y in range(m):
                    J[a * m + x][b * m + y] = blk[x][y]
    return J


def is_psd(A):
    """Exact positive semidefiniteness of a Hermitian matrix over Q(i), by symmetric pivoting:
    a negative pivot or a zero pivot with a nonzero row refutes it; a positive pivot is
    eliminated by its Schur complement."""
    A = [row[:] for row in A]
    if A != adj(A):
        return False
    while A:
        d = [A[i][i][0] for i in range(len(A))]
        if any(x < 0 for x in d):
            return False
        piv = next((i for i, x in enumerate(d) if x > 0), None)
        if piv is None:
            return all(z == Z0 for row in A for z in row)
        p = d[piv]
        for i in range(len(A)):
            if d[i] == 0 and any(z != Z0 for z in A[i]):
                return False
        v = [A[i][piv] for i in range(len(A))]
        keep = [i for i in range(len(A)) if i != piv]
        A = [[gadd(A[i][j], gmul(g(-1 / p), gmul(v[i], gconj(v[j])))) for j in keep] for i in keep]
    return True


def partial_trace_out(J, n, m):
    return [[_sum(J[a * m + x][b * m + x] for x in range(m)) for b in range(n)] for a in range(n)]


def tensor_identity(phi, n, k):
    """phi (x) id_k on (n k) x (n k) matrices, the first factor being the input of phi."""
    def out(rho):
        res = None
        for p in range(k):
            for q in range(k):
                blk = [[rho[a * k + p][b * k + q] for b in range(n)] for a in range(n)]
                img = phi(blk)
                m = len(img)
                if res is None:
                    res = zeros(m * k)
                for x in range(m):
                    for y in range(m):
                        res[x * k + p][y * k + q] = img[x][y]
        return res
    return out


def claim_shadow(fam, K):
    """Refuse a claimed population shadow that differs from the computed one."""
    got = shadow(fam)
    if got != [[_q(x) for x in row] for row in K]:
        raise Refusal(f"claimed shadow {K} differs from the computed shadow {got}")
    return True


def _choi_diag_map(K, rho):
    m, n = len(K), len(K[0])
    return [[(g(sum((_q(K[h][a]) * rho[a][a][0] for a in range(n)), F(0)),
               sum((_q(K[h][a]) * rho[a][a][1] for a in range(n)), F(0))) if h == hh else Z0)
             for hh in range(m)] for h in range(m)]


def choi_diagonal_lift_apply(K, rho):
    """The map with diagonal Choi matrix sum K(h|g) |g><g| (x) |h><h|; refused for a signed K."""
    if any(_q(x) < 0 for row in K for x in row):
        raise Refusal("signed kernel: Choi diagonal has a negative entry, not CP")
    return _choi_diag_map(K, rho)


def _isqrt(n):
    if n < 0:
        return None
    r = math.isqrt(n)
    return r if r * r == n else None


def _sqrt_q(x):
    a, b = _isqrt(x.numerator), _isqrt(x.denominator)
    return None if a is None or b is None else F(a, b)


# ---------------------------------------------------------------- phase averages
def phase_group(elems):
    els = [g(*e) for e in elems]
    for t in els:
        if gnorm(t) != 1:
            raise Refusal(f"phase {t} is not a unit")
    return els


def phase_sum(rho, G):
    n = len(rho)
    acc = zeros(n)
    for ds in itertools.product(G, repeat=n):
        D = [[ds[i] if i == j else Z0 for j in range(n)] for i in range(n)]
        acc = madd(acc, mmul(mmul(D, rho), adj(D)))
    return acc


def claim_dephases(G, n):
    """Refuse a dephasing claim that fails on some matrix unit."""
    for j in range(n):
        for k in range(n):
            if phase_sum(unit(n, j, k), G) != scale(F(len(G)) ** n, diag_part(unit(n, j, k))):
                raise Refusal(f"phase list of size {len(G)} does not dephase at n = {n}")
    return True


# ---------------------------------------------------------------- two squares
def is_two_squares_int(N):
    if N < 0:
        return False
    a = 0
    while a * a <= N:
        if _isqrt(N - a * a) is not None:
            return True
        a += 1
    return False


def is_two_rational_squares(q):
    q = _q(q)
    return is_two_squares_int(q.numerator * q.denominator)


def gaussian_preimage_exists(p):
    p = [_q(x) for x in p]
    if any(x < 0 for x in p) or sum(p) != 1:
        raise Refusal("not a probability vector")
    nz = [x for x in p if x]
    return all(is_two_rational_squares(a * b) for a in nz for b in nz)


def rational_preimage_exists(p):
    p = [_q(x) for x in p]
    nz = [x for x in p if x]
    return all(_sqrt_q(a * b) is not None for a in nz for b in nz)


def projection(c):
    w = [gnorm(z) for z in c]
    t = sum(w, F(0))
    return [x / t for x in w]


# ---------------------------------------------------------------- fixtures
H = [[1, 1], [1, -1]]
X = [[0, 1], [1, 0]]
Y = [[0, (0, -1)], [(0, 1), 0]]
ZZ = [[1, 0], [0, -1]]
I2 = [[1, 0], [0, 1]]
P0 = [[1, 0], [0, 0]]
P1 = [[0, 0], [0, 1]]
PLUS = gm([[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]])
KET0 = gm([[1, 0], [0, 0]])


def _hadamard():
    return channel([(F(1, 2), H)])


def _h_then_dephase():
    return channel([(F(1, 2), [[1, 1], [0, 0]]), (F(1, 2), [[0, 0], [1, -1]])])


def _depolarising():
    return channel([(F(1, 4), I2), (F(1, 4), X), (F(1, 4), Y), (F(1, 4), ZZ)])


def _dephasing():
    return channel([(1, P0), (1, P1)])


def _rot():
    return [[F(3, 5), F(-4, 5)], [F(4, 5), F(3, 5)]]


def _compose(first, second):
    return [(w1 * w2, mmul(B, A)) for w1, A in first for w2, B in second]


def _valid_cases():
    half = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]

    def shadow_does_not_fix_channel():
        hc, hd, dp = _hadamard(), _h_then_dephase(), _depolarising()
        assert claim_shadow(hc, half) and claim_shadow(dp, half) and claim_shadow(hd, half)
        assert shadow(hc) == shadow(hd) == shadow(dp) == half
        assert apply(hc, KET0) == PLUS and apply(dp, KET0) == scale(F(1, 2), eye(2))
        assert apply(hd, KET0) == scale(F(1, 2), eye(2))
        assert apply(hd, PLUS) == KET0 and apply(dp, PLUS) == scale(F(1, 2), eye(2))
        flip = channel([(1, X)])
        flip_deph = channel([(1, [[0, 1], [0, 0]]), (1, [[0, 0], [1, 0]])])
        assert shadow(flip) == shadow(flip_deph) == [[0, 1], [1, 0]]
        assert apply(flip, PLUS) == PLUS and apply(flip_deph, PLUS) == scale(F(1, 2), eye(2))
        ident, deph = channel([(1, I2)]), _dephasing()
        assert shadow(ident) == shadow(deph) == [[1, 0], [0, 1]]
        assert apply(ident, PLUS) != apply(deph, PLUS)
        return "one shadow J/2 for H, H-then-dephase, depolarising; pairwise different actions"

    def shadow_is_choi_diagonal():
        for fam in (_hadamard(), _depolarising(), channel([(1, X)]), _dephasing(),
                    channel([(1, _rot())])):
            K, J = shadow(fam), choi(fam)
            n, m = len(K[0]), len(K)
            for a in range(n):
                for h in range(m):
                    assert J[a * m + h][a * m + h] == g(K[h][a])
            assert all(sum(K[j][i] for j in range(m)) == 1 for i in range(n))
        return "K(h|g) = J_(g,h),(g,h) on five channels; columns sum to one"

    def shadow_depends_on_basis():
        Hn = scale(F(1, 2), gm(H))  # H/2, and H H = 2 I, so H^-1 = H/2
        flip = channel([(1, X)])
        rotated = [(w, mmul(mmul(Hn, A), gm(H))) for w, A in flip]
        assert shadow(flip) == [[0, 1], [1, 0]] and shadow(channel(rotated)) == [[1, 0], [0, 1]]
        return "bit flip: swap kernel in the standard basis, identity in the Hadamard basis"

    def composition_defect():
        r = channel([(1, _rot())])
        rt = channel([(1, [[F(3, 5), F(4, 5)], [F(-4, 5), F(3, 5)]])])
        both = channel(_compose(r, rt))
        assert shadow(both) == [[1, 0], [0, 1]]
        assert rmul(shadow(rt), shadow(r)) == [[F(337, 625), F(288, 625)], [F(288, 625), F(337, 625)]]
        hh = channel(_compose(_hadamard(), _hadamard()))
        assert shadow(hh) == [[1, 0], [0, 1]] and rmul(half, half) == half
        flip = channel([(1, X)])
        assert shadow(channel(_compose(flip, r))) == rmul(shadow(r), shadow(flip))
        return "K(R^T R) = I but K(R^T)K(R) = [[337,288],[288,337]]/625; K_H^2 = K_H; permutation first composes"

    def measure_prepare_lift():
        K = [[F(9, 25), 0], [F(16, 25), 1]]
        fam = lift(K)
        assert shadow(fam) == K
        J = choi(fam)
        assert [J[i][i] for i in range(4)] == [g(F(9, 25)), g(F(16, 25)), g(0), g(1)]
        assert all(J[i][j] == Z0 for i in range(4) for j in range(4) if i != j)
        out = apply(fam, PLUS)
        assert out == diag_part(out) and [out[0][0], out[1][1]] == [g(F(9, 50)), g(F(41, 50))]
        Kg = [[F(1, 2), 0, F(2, 5)], [F(1, 3), F(3, 4), 0], [F(1, 6), F(1, 4), F(3, 5)]]
        assert all(sum(Kg[h][a] for h in range(3)) == 1 for a in range(3))
        Jg = choi_of_map(lambda r: choi_diagonal_lift_apply(Kg, r), 3, 3)
        # CP: the Choi matrix is diagonal with entries K(h|g) >= 0, hence PSD (checked exactly);
        # TP: its partial trace over the output is the identity.
        assert Jg == diag_part(Jg) and is_psd(Jg) and partial_trace_out(Jg, 3, 3) == eye(3)
        assert [Jg[a * 3 + h][a * 3 + h][0] for a in range(3) for h in range(3)] == \
            [Kg[h][a] for a in range(3) for h in range(3)]
        for a in range(3):
            o = choi_diagonal_lift_apply(Kg, unit(3, a, a))
            assert [o[h][h][0] for h in range(3)] == [Kg[h][a] for h in range(3)]
        coh = gm([[F(1, 2), F(1, 2), 0], [F(1, 2), F(1, 2), 0], [0, 0, 0]])
        o = choi_diagonal_lift_apply(Kg, coh)
        assert o == diag_part(o)
        # lift (x) id_2: Choi PSD and trace preserving; the signed column shear [[2,1],[-1,0]]
        # (column sums 1) fails the same PSD test, and so does the transpose map (a control).
        lt = tensor_identity(lambda r: apply(fam, r), 2, 2)
        Jt = choi_of_map(lt, 4, 4)
        assert is_psd(Jt) and partial_trace_out(Jt, 4, 4) == eye(4)
        shear_c = [[2, 1], [-1, 0]]
        st = tensor_identity(lambda r: _choi_diag_map(shear_c, r), 2, 2)
        Js = choi_of_map(st, 4, 4)
        assert partial_trace_out(Js, 4, 4) == eye(4) and not is_psd(Js)
        Jtr = choi_of_map(lambda r: [[r[j][i] for j in range(2)] for i in range(2)], 2, 2)
        assert not is_psd(Jtr) and is_psd(choi(_depolarising()))
        return ("Kraus sqrt(K)|j><i| rational, Choi diag(9,16,0,25)/25, coherence erased; "
                "Choi-diagonal lift of a 3x3 kernel CPTP; lift (x) id_2 CPTP, signed shear (x) id_2 not CP")

    def amplitude_damping_shadow():
        damp = channel([(1, [[1, 0], [0, F(3, 5)]]), (1, [[0, F(4, 5)], [0, 0]])])
        K = shadow(damp)
        assert K == [[1, F(16, 25)], [0, F(9, 25)]]
        pushed = [K[0][0] - K[0][1], K[1][0] - K[1][1]]
        assert pushed == [F(9, 25), F(-9, 25)] and abs(pushed[0]) + abs(pushed[1]) == F(18, 25)
        out = apply(damp, gm(ZZ))
        assert [out[0][0], out[1][1]] == [g(F(9, 25)), g(F(-9, 25))]
        return "decay probability 16/25; (1,-1) -> (9/25,-9/25), l1 18/25"

    def stochastic_l1_contraction_box():
        mixing = [[F(1, 2), 0, F(2, 5)], [F(1, 3), F(3, 4), 0], [F(1, 6), F(1, 4), F(3, 5)]]
        coarse = [[F(1, 4), 1, F(1, 2)], [F(3, 4), 0, F(1, 2)], [0, 0, 0]]
        cycle = [[0, 0, 1], [1, 0, 0], [0, 1, 0]]
        strict = {}
        for name, T in (("mixing", mixing), ("coarse", coarse), ("cycle", cycle)):
            s = 0
            for x in itertools.product(range(-2, 3), repeat=3):
                y = [sum((F(T[i][j]) * x[j] for j in range(3)), F(0)) for i in range(3)]
                l1x, l1y = sum(abs(v) for v in x), sum(abs(v) for v in y)
                assert l1y <= l1x
                s += l1y < l1x
            strict[name] = s
        assert strict["mixing"] > 0 and strict["coarse"] > 0 and strict["cycle"] == 0
        avg = [[F(1, 2), F(1, 2)], [F(1, 2), F(1, 2)]]
        assert [avg[0][0] - avg[0][1], avg[1][0] - avg[1][1]] == [0, 0]
        return f"contraction on 125 vectors; strict counts {strict}"

    def phase_average_dephasing():
        mu2 = phase_group([(1, 0), (-1, 0)])
        mu4 = phase_group([(1, 0), (0, 1), (-1, 0), (0, -1)])
        for G in (mu2, mu4):
            for n in (1, 2, 3):
                claim_dephases(G, n)
        c = [g(3), g(4)]
        rho = [[gmul(a, gconj(b)) for b in c] for a in c]
        u = [g(1), g(1)]
        corr = _sum(g(gnorm(_sum(gmul(gconj(u[j]), gmul(t, c[j])) for j in range(2)))) for t in mu4)
        indep = _sum(g(gnorm(_sum(gmul(gconj(u[j]), gmul(ds[j], c[j])) for j in range(2))))
                     for ds in itertools.product(mu4, repeat=2))
        assert corr == g(196) and indep == g(16 * 25) and corr[0] - 4 * 25 == 4 * (2 * 3 * 4) == 96
        assert phase_sum(rho, mu4) == scale(16, diag_part(rho))
        A = gm([[1, (2, 1)], [(0, -1), 3]])
        B = gm([[(1, 1), 2], [5, (0, 2)]])
        L, R = gm([[2, 0], [0, (0, 1)]]), gm([[(1, -1), 0], [0, 3]])
        assert diag_part(mmul(mmul(L, A), R)) == mmul(mmul(L, diag_part(A)), R)
        assert trace(mmul(diag_part(A), B)) == trace(mmul(A, diag_part(B)))
        assert diag_part(diag_part(A)) == diag_part(A)
        return "mu2, mu4 dephase for n = 1..3; common phase 196 vs 100 (gap 96); bimodule laws"

    def decoherence_functional():
        def dfun(rho, Cs):
            return [[trace(mmul(mmul(Cj, rho), adj(Ck))) for Ck in Cs] for Cj in Cs]
        C1, C2 = gm([[1, 1], [0, 0]]), gm([[1, 0], [1, 1]])
        D = dfun(eye(2), [C1, C2])
        assert D == gm([[2, 1], [1, 3]])
        grouped = trace(mmul(mmul(madd(C1, C2), eye(2)), adj(madd(C1, C2))))
        assert grouped == g(7) and grouped[0] - 5 == 2 * D[0][1][0]
        E1, E2 = eye(2), gm([[(0, 1), 0], [0, 0]])
        rho0 = gm(P0)
        Dc = dfun(rho0, [E1, E2])
        z = [g(1), ZI]
        form = _sum(gmul(gmul(gconj(z[j]), z[k]), Dc[j][k]) for j in range(2) for k in range(2))
        Aconj = madd([[gmul(gconj(z[0]), x) for x in r] for r in E1],
                     [[gmul(gconj(z[1]), x) for x in r] for r in E2])
        Bplain = madd([[gmul(z[0], x) for x in r] for r in E1], [[gmul(z[1], x) for x in r] for r in E2])
        assert form == g(4) == trace(mmul(mmul(Aconj, rho0), adj(Aconj)))
        assert trace(mmul(mmul(Bplain, rho0), adj(Bplain))) == g(0) != form
        K1, K2 = gm([[1, 1], [0, 0]]), gm([[0, -1], [0, 1]])
        assert madd(K1, K2) == eye(2)
        assert madd(mmul(adj(K1), K1), mmul(adj(K2), K2)) != eye(2)
        assert trace(dfun(gm(P1), [K1, K2])) == g(3) and trace(dfun(gm(P0), [K1, K2])) == g(1)
        b = F(1, 4)
        DA = [[g(F(1, 2)), g(0, b)], [g(0, -b), g(F(1, 2))]]
        prod = gmul(DA[0][1], DA[0][1])
        assert DA[0][1][0] == 0 and prod == g(-b * b) and 2 * prod[0] == F(-1, 8)
        return "D = [[2,1],[1,3]], grouped 7, residual 2; conj form 4 vs plain 0; trace 3 without completeness; (ib)^2 = -b^2"

    def simplex_preimages():
        assert not gaussian_preimage_exists([F(1, 4), F(3, 4)])
        assert gaussian_preimage_exists([F(1, 3), F(2, 3)]) and not rational_preimage_exists([F(1, 3), F(2, 3)])
        lift13 = [g(0, F(1, 3)), g(F(1, 3), F(1, 3))]
        assert projection(lift13) == [F(1, 3), F(2, 3)]
        for p in ([F(1, 2), F(1, 2)], [0, 1], [F(1, 7), F(2, 7), F(4, 7)]):
            assert gaussian_preimage_exists(p)
        assert not gaussian_preimage_exists([F(1, 10), F(1, 5), F(3, 10), F(2, 5)])
        return "(1/4,3/4) no Gaussian preimage; (1/3,2/3) Gaussian, none in Q^2"

    return [(n, f) for n, f in sorted(locals().items()) if callable(f) and n != "half"]


def _refusal_cases():
    def leaky():
        channel([(1, [[2, 0], [0, 1]])])

    def signed_lift():
        lift([[F(3, 2), 0], [F(-1, 2), 1]])

    def signed_choi_lift():
        choi_diagonal_lift_apply([[F(3, 2), 0], [F(-1, 2), 1]], eye(2))

    def float_entry():
        channel([(1, [[1.0, 0], [0, 1]])])

    def non_unit_phase():
        phase_group([(1, 0), (1, 1)])

    def forged_shadow():
        claim_shadow(_hadamard(), [[1, 0], [0, 1]])

    def trivial_group_dephasing():
        claim_dephases(phase_group([(1, 0)]), 2)

    def not_probability():
        gaussian_preimage_exists([F(1, 2), F(1, 3)])

    return [("refusal:" + n, f) for n, f in sorted(locals().items()) if callable(f)]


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
