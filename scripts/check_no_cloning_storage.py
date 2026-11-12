#!/usr/bin/env python3
"""Exact check of the no-cloning obstruction values and of the 3/4 bound for classical
storage of a qubit. Every figure is FINITE_COMPUTATION over Q(i).

Sources (read-only references, reconstructed from the stated claims; nothing is copied and no
legacy data file is loaded):
- PFP 8050c66900899771766f33e8f5fdd200b7dd9120, code/rust/core_quantum_physics/src/no_cloning.rs
  (`exact_obstruction` t(1 - t), `cloning_witness`, `broadcasting_witness` and the
  symmetric cloning fidelity formula) and code/rust/tests/core_quantum_physics/
  states_channels_exact_tests.rs (test
  `no_cloning_obstruction_and_broadcasting_are_phase_independent`: 1/4, 0, 0, a
  noncommuting pair, 5/6).
- PFP 8050c66..., code/rust/core_quantum_physics/src/classical_storage.rs (measure-and-prepare
  channel, survival on Z+, Z-, X+, X-, slacks d_l = w_l - f_X s_X - f_Z s_Z, the identity
  3/4 - S = sum_l d_l / 8) and code/rust/tests/core_quantum_physics/classical_storage.rs
  (Z storage, rotated storage, refined letters, Y storage, identity channel).
- TFQM 127b1519ded2786543d727ecb666dcdf079c1795,
  dag/derivations/30_constructor_theory/tfq_2009_ct_qubit_no_cloning_finite_target.md (six
  Pauli eigenstates: clone-sum defect -1/2, the census of 64 subsets; the record's note says
  13 subsets, the count here is 10) and dag/derivations/13_finite_qm_information/
  tfq_2612_qi_no_cloning_pair.md (the cleared pair (5, 0), (3, 4)).

No-cloning values. For rays u, v the transition t = |<u, v>|^2 / (<u, u> <v, v>) and the
obstruction t (1 - t), zero exactly when t is 0 or 1. A finite family is reported clonable
by the Gram test exactly when every pair has t in {0, 1}; the first obstructing pair is
returned otherwise. This is the Gram obstruction of
`WitnessedDifference.NoCloningStorage.no_cloning_pair`; no cloner is constructed for an
orthogonal family. Broadcasting: a pair of density matrices that does not commute is
reported, the theorem that this forbids broadcasting (Barnum et al.) is cited, not checked.
The optimal symmetric N to M cloning fidelity N/M + (M - N)(N + 1)/(M (N + d)) is a cited
formula evaluated exactly; it is not derived here.

Classical storage. A measure-and-prepare channel is a list of effects F_l and preparations
s_l over Q(i). It is accepted only when every F_l is Hermitian and positive semidefinite,
sum_l F_l = I, and every s_l is Hermitian, positive semidefinite and of trace 1 (2 x 2
positivity is read as nonnegative diagonal and nonnegative determinant). The survival of a
probe P is tr(P Phi(P)) with Phi(rho) = sum_l tr(F_l rho) s_l, computed by matrix products;
S is the average over Z+, Z-, X+, X-. Each case checks S <= 3/4, d_l >= 0 and the identity
3/4 - S = sum_l d_l / 8, all from the matrices. This is the statement of
`storage_gap_identity`, `slack_nonneg` and `storage_bound` in the Lean module, here replayed on
explicit channels only, not for all channels.

Not checked: anything beyond these finite cases; floats and bools are refused.

Usage: python3 scripts/check_no_cloning_storage.py [--json]
Exit status 0 exactly when every valid control is accepted and every adversarial control is
refused.
"""
from __future__ import annotations

import argparse
import importlib.util
import json
import sys
from fractions import Fraction
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "check_cycle_balance_phi1", ROOT / "scripts/check_cycle_balance_phi1.py")
_CB = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(_CB)

Refusal = _CB.Refusal          # the shared refusal type of the exact checks

# ---------------------------------------------------------------- Q(i) and 2 x 2 matrices
ZERO = (Fraction(0), Fraction(0))
ONE = (Fraction(1), Fraction(0))


def g(re, im=0):
    for x in (re, im):
        if type(x) not in (int, Fraction):
            raise Refusal(f"entry {x!r} is not an exact rational")
    return (Fraction(re), Fraction(im))


def gadd(a, b):
    return (a[0] + b[0], a[1] + b[1])


def gmul(a, b):
    return (a[0] * b[0] - a[1] * b[1], a[0] * b[1] + a[1] * b[0])


def gconj(a):
    return (a[0], -a[1])


def check_matrix(m, name="matrix"):
    if not isinstance(m, (list, tuple)) or not m:
        raise Refusal(f"{name}: not a nonempty matrix")
    k = len(m)
    out = []
    for row in m:
        if not isinstance(row, (list, tuple)) or len(row) != k:
            raise Refusal(f"{name}: not square")
        r = []
        for e in row:
            if not isinstance(e, tuple) or len(e) != 2:
                raise Refusal(f"{name}: entry {e!r} is not a Gaussian rational pair")
            r.append(g(e[0], e[1]))
        out.append(tuple(r))
    return tuple(out)


def ident(k):
    return tuple(tuple(ONE if i == j else ZERO for j in range(k)) for i in range(k))


def zeros(k):
    return tuple(tuple(ZERO for _ in range(k)) for _ in range(k))


def mmul(a, b):
    k = len(a)
    out = []
    for i in range(k):
        row = []
        for j in range(k):
            acc = ZERO
            for l in range(k):
                acc = gadd(acc, gmul(a[i][l], b[l][j]))
            row.append(acc)
        out.append(tuple(row))
    return tuple(out)


def madd(a, b):
    return tuple(tuple(gadd(x, y) for x, y in zip(ra, rb)) for ra, rb in zip(a, b))


def mscale(a, s):
    return tuple(tuple(gmul(s, x) for x in r) for r in a)


def kron(a, b):
    ka, kb = len(a), len(b)
    return tuple(tuple(gmul(a[i // kb][j // kb], b[i % kb][j % kb]) for j in range(ka * kb))
                 for i in range(ka * kb))


def comm(a, b):
    return madd(mmul(a, b), mscale(mmul(b, a), g(-1)))


def trace(a):
    acc = ZERO
    for i in range(len(a)):
        acc = gadd(acc, a[i][i])
    return acc


PX = ((ZERO, ONE), (ONE, ZERO))
PY = ((ZERO, g(0, -1)), (g(0, 1), ZERO))
PZ = ((ONE, ZERO), (ZERO, g(-1)))

HALF = Fraction(1, 2)
THREE_QUARTERS = Fraction(3, 4)


# ---------------------------------------------------------------- vectors and rays
def check_vector(v, name="vector"):
    if not isinstance(v, (list, tuple)) or not v:
        raise Refusal(f"{name}: not a nonempty vector")
    out = []
    for e in v:
        if not isinstance(e, tuple) or len(e) != 2:
            raise Refusal(f"{name}: entry {e!r} is not a Gaussian rational pair")
        out.append(g(e[0], e[1]))
    return tuple(out)


def inner(u, v):
    if len(u) != len(v):
        raise Refusal("vectors of different lengths")
    acc = ZERO
    for a, b in zip(u, v):
        acc = gadd(acc, gmul(gconj(a), b))
    return acc


def norm2(z):
    return z[0] * z[0] + z[1] * z[1]


def transition(u, v):
    u, v = check_vector(u, "u"), check_vector(v, "v")
    nu, nv = inner(u, u)[0], inner(v, v)[0]
    if nu == 0 or nv == 0:
        raise Refusal("zero vector has no ray")
    return norm2(inner(u, v)) / (nu * nv)


def obstruction(u, v):
    t = transition(u, v)
    return t * (1 - t)


def cloning_witness(family):
    if not family:
        raise Refusal("empty family")
    for i in range(len(family)):
        for j in range(i):
            t = transition(family[i], family[j])
            if t not in (0, 1):
                return (j, i, t)
    return None


def density(v):
    v = check_vector(v)
    n = inner(v, v)[0]
    if n == 0:
        raise Refusal("zero vector has no density matrix")
    return tuple(tuple(gmul((a[0] / n, a[1] / n), gconj(b)) for b in v) for a in v)


def broadcasting_witness(states):
    if not states:
        raise Refusal("empty family")
    for i in range(len(states)):
        for j in range(i):
            if comm(states[i], states[j]) != zeros(len(states[i])):
                return (j, i)
    return None


def cloning_fidelity(d, n, m):
    for x in (d, n, m):
        if type(x) is not int:
            raise Refusal(f"parameter {x!r} is not an integer")
    if d < 2 or n < 1 or m < n:
        raise Refusal("need d >= 2, n >= 1, m >= n")
    return Fraction(n, m) + Fraction((m - n) * (n + 1), m * (n + d))


# ---------------------------------------------------------------- six Pauli states
SIX = {
    "z+": ((1, 0), (0, 0)), "z-": ((0, 0), (1, 0)),
    "x+": ((1, 0), (1, 0)), "x-": ((1, 0), (-1, 0)),
    "y+": ((1, 0), (0, 1)), "y-": ((1, 0), (0, -1)),
}


def six_state_census():
    names = list(SIX)
    ok = []
    for k in range(len(names) + 1):
        for sub in combinations(names, k):
            if not sub or cloning_witness([SIX[s] for s in sub]) is None:
                ok.append(sub)
    return ok


def clone_sum_defect():
    """(|0><0|^2 + |1><1|^2) - (|+><+|^2 + |-><-|^2) over Q(i)."""
    r = {s: density(SIX[s]) for s in ("z+", "z-", "x+", "x-")}
    left = madd(kron(r["z+"], r["z+"]), kron(r["z-"], r["z-"]))
    right = madd(kron(r["x+"], r["x+"]), kron(r["x-"], r["x-"]))
    completeness = madd(r["z+"], r["z-"]) == madd(r["x+"], r["x-"])
    return completeness, madd(left, mscale(right, g(-1)))


# ---------------------------------------------------------------- classical storage
def is_hermitian(m):
    k = len(m)
    return all(m[i][j] == gconj(m[j][i]) for i in range(k) for j in range(k))


def psd2(m):
    """2 x 2 Hermitian positivity: nonnegative diagonal and nonnegative determinant."""
    a, d, b = m[0][0][0], m[1][1][0], m[0][1]
    return a >= 0 and d >= 0 and a * d - norm2(b) >= 0


def real_pair(a, b):
    v = trace(mmul(a, b))
    if v[1] != 0:
        raise Refusal("trace pairing is not real")
    return v[0]


def check_storage(effects, preparations):
    if not effects or len(effects) != len(preparations):
        raise Refusal("each effect needs exactly one preparation")
    effects = [check_matrix(f, "effect") for f in effects]
    preparations = [check_matrix(s, "preparation") for s in preparations]
    for f in effects + preparations:
        if len(f) != 2:
            raise Refusal("the X/Z score needs qubit input and output")
        if not is_hermitian(f):
            raise Refusal("a matrix is not Hermitian")
    if any(not psd2(f) for f in effects):
        raise Refusal("an effect is not positive semidefinite")
    total = zeros(2)
    for f in effects:
        total = madd(total, f)
    if total != ident(2):
        raise Refusal("effects do not sum to the identity")
    for s in preparations:
        if not psd2(s):
            raise Refusal("a preparation is not positive semidefinite")
        if trace(s) != ONE:
            raise Refusal("a preparation does not have trace 1")
    return effects, preparations


def probes():
    i2 = ident(2)
    h = g(HALF)
    return [mscale(madd(i2, PZ), h), mscale(madd(i2, mscale(PZ, g(-1))), h),
            mscale(madd(i2, PX), h), mscale(madd(i2, mscale(PX, g(-1))), h)]


def apply_channel(effects, preparations, rho):
    out = zeros(2)
    for f, s in zip(effects, preparations):
        out = madd(out, mscale(s, g(real_pair(f, rho))))
    return out


def raw_average(effects, preparations):
    """S computed with no admission check, for negative controls only."""
    return sum((real_pair(p, apply_channel(effects, preparations, p)) for p in probes()),
               Fraction(0)) / 4


def storage_certificate(effects, preparations):
    effects, preparations = check_storage(effects, preparations)
    survival = [real_pair(p, apply_channel(effects, preparations, p)) for p in probes()]
    average = sum(survival, Fraction(0)) / 4
    slacks = []
    for f, s in zip(effects, preparations):
        w = real_pair(f, ident(2))
        fx, fz = real_pair(f, PX), real_pair(f, PZ)
        sx, sz = real_pair(s, PX), real_pair(s, PZ)
        if fx * fx + fz * fz > w * w or sx * sx + sz * sz > 1:
            raise Refusal("Bloch bound failed on an accepted letter")
        slacks.append(w - fx * sx - fz * sz)
    gap = THREE_QUARTERS - average
    if any(d < 0 for d in slacks) or gap < 0 or gap != sum(slacks, Fraction(0)) / 8:
        raise Refusal("storage-margin identity failed")
    return {"survival": survival, "average": average, "gap": gap, "slacks": slacks}


def proj(v):
    return density(v)


def herm(a, d, b=(0, 0)):
    """[[a, b], [conj b, d]] with rational a, d and Gaussian b."""
    return ((g(a), g(*b)), (gconj(g(*b)), g(d)))


def axis_projectors(cx, cz):
    """(I +- (cx X + cz Z)) / 2 for a rational unit axis."""
    if cx * cx + cz * cz != 1:
        raise Refusal("axis is not a unit vector")
    i2 = ident(2)
    ax = madd(mscale(PX, g(cx)), mscale(PZ, g(cz)))
    h = g(HALF)
    return [mscale(madd(i2, ax), h), mscale(madd(i2, mscale(ax, g(-1))), h)]


AXES = [(Fraction(3, 5), Fraction(4, 5)), (Fraction(5, 13), Fraction(12, 13)),
        (Fraction(8, 17), Fraction(-15, 17)), (Fraction(0), Fraction(1)),
        (Fraction(1), Fraction(0)), (Fraction(-7, 25), Fraction(24, 25))]


def sweep():
    """Projective or noisy measurement along one rational axis, preparations along another:
    every pair of axes, with effect noise 0, 1/3, 1/2. Returns the largest S seen."""
    best = Fraction(0)
    for m_axis in AXES:
        for p_axis in AXES:
            for noise in (Fraction(0), Fraction(1, 3), Fraction(1, 2)):
                e = axis_projectors(*m_axis)
                e = [madd(mscale(f, g(1 - noise)), mscale(ident(2), g(noise / 2))) for f in e]
                c = storage_certificate(e, axis_projectors(*p_axis))
                best = max(best, c["average"])
    return best


# ---------------------------------------------------------------- cases
def _valid_cases():
    plus = ((1, 0), (1, 0))
    ket0, ket1 = ((1, 0), (0, 0)), ((0, 0), (1, 0))
    i_plus = ((0, 1), (0, 1))
    cases = []

    def case(name, fn):
        cases.append((name, fn))

    case("obstruction_zero_plus", lambda: obstruction(ket0, plus) == Fraction(1, 4))
    case("obstruction_phase_pair", lambda: obstruction(plus, i_plus) == 0)
    case("obstruction_orthogonal", lambda: obstruction(ket0, ket1) == 0)
    def cleared_pair():
        psi, phi = check_vector(((5, 0), (0, 0))), check_vector(((3, 0), (4, 0)))
        z, npsi, nphi = inner(psi, phi), inner(psi, psi), inner(phi, phi)
        # a Gram-preserving cloner with blank psi would need z * z = z * <psi, psi>
        return (z == g(15) and npsi == nphi == g(25) and gmul(z, z) != gmul(z, npsi)
                and norm2(z) != npsi[0] * nphi[0]
                and transition(psi, phi) == Fraction(9, 25)
                and obstruction(psi, phi) == Fraction(144, 625))
    case("cleared_pair_50_34", cleared_pair)
    case("gram_witness_basis_clonable", lambda: cloning_witness([ket0, ket1]) is None)
    case("gram_witness_six_states", lambda: cloning_witness(list(SIX.values()))
         == (0, 2, Fraction(1, 2)))
    case("broadcasting_zero_plus_noncommuting", lambda: broadcasting_witness(
        [density(ket0), density(plus)]) == (0, 1))
    case("broadcasting_commuting_pair", lambda: broadcasting_witness(
        [density(ket0), density(ket1)]) is None)
    case("cloning_fidelity_five_sixths", lambda: cloning_fidelity(2, 1, 2) == Fraction(5, 6))
    case("cloning_fidelity_no_copy", lambda: cloning_fidelity(2, 1, 1) == 1)

    def census():
        ok = six_state_census()
        pairs = sorted(s for s in ok if len(s) == 2)
        return (len(ok) == 10 and max(len(s) for s in ok) == 2
                and pairs == [("x+", "x-"), ("y+", "y-"), ("z+", "z-")])
    case("six_state_census_ten", census)

    def defect():
        completeness, dmat = clone_sum_defect()
        return (completeness and dmat[0][3] == g(Fraction(-1, 2))
                and dmat[3][0] == g(Fraction(-1, 2)))
    case("clone_sum_defect_half", defect)

    zp, zm = proj(ket0), proj(ket1)
    xp, xm = proj(plus), proj(((1, 0), (-1, 0)))
    yp, ym = proj(((1, 0), (0, 1))), proj(((1, 0), (0, -1)))

    def z_storage():
        c = storage_certificate([zp, zm], [zp, zm])
        return (c["survival"] == [1, 1, HALF, HALF] and c["average"] == THREE_QUARTERS
                and c["slacks"] == [0, 0])
    case("z_storage_attains", z_storage)

    def rotated():
        e = axis_projectors(Fraction(3, 5), Fraction(4, 5))
        c = storage_certificate(e, e)
        return (c["survival"] == [Fraction(41, 50), Fraction(41, 50), Fraction(17, 25),
                                  Fraction(17, 25)]
                and c["average"] == THREE_QUARTERS and c["slacks"] == [0, 0])
    case("rotated_storage_attains", rotated)

    def refined():
        states = [zp, zm, xp, xm]
        e = [mscale(s, g(HALF)) for s in states] + [zeros(2)]
        c = storage_certificate(e, states + [xp])
        return c["survival"] == [THREE_QUARTERS] * 4 and c["slacks"] == [0] * 5
    case("refined_letters_attain", refined)

    def y_storage():
        c = storage_certificate([yp, ym], [yp, ym])
        return c["average"] == HALF and c["gap"] == Fraction(1, 4) and c["slacks"] == [1, 1]
    case("y_storage_margin", y_storage)

    def trivial():
        c = storage_certificate([ident(2)], [zp])
        return c["average"] == HALF and c["slacks"] == [2]
    case("ignore_input_storage", trivial)

    def identity_channel():
        return sum((real_pair(p, p) for p in probes()), Fraction(0)) / 4 == 1
    case("identity_channel_scores_one", identity_channel)

    case("sweep_never_exceeds", lambda: sweep() == THREE_QUARTERS)

    def unchecked_nonpositive():
        # the effects of refuse_nonpositive_effect, scored without the positivity check
        e = [herm(1, 0, (1, 0)), herm(0, 1, (-1, 0))]
        return raw_average(e, [xp, xm]) == 1 and not psd2(e[0])
    case("nonpositive_effect_would_score_one", unchecked_nonpositive)
    return cases


def _refusal_cases():
    zp, zm = herm(1, 0), herm(0, 1)
    xp = herm(HALF, HALF, (HALF, 0))
    cases = []

    def case(name, fn):
        cases.append((name, fn))

    # a nonpositive effect pair summing to I with |+>, |-> preparations would score S = 1
    case("refuse_nonpositive_effect", lambda: storage_certificate(
        [herm(1, 0, (1, 0)), herm(0, 1, (-1, 0))],
        [xp, herm(HALF, HALF, (-HALF, 0))]))
    case("refuse_effects_not_identity", lambda: storage_certificate(
        [ident(2), ident(2)], [zp, zm]))
    case("refuse_preparation_trace_two", lambda: storage_certificate(
        [zp, zm], [herm(2, 0), herm(0, 2)]))
    case("refuse_nonpositive_preparation", lambda: storage_certificate(
        [zp, zm], [herm(2, -1), herm(-1, 2)]))
    # definite X = Z = +1 letter: trace 1 but not positive
    case("refuse_fake_xz_letter", lambda: storage_certificate(
        [zp, zm], [herm(1, 0, (HALF, 0)), zm]))
    case("refuse_outcome_count", lambda: storage_certificate([zp, zm], [zp]))
    case("refuse_non_hermitian", lambda: storage_certificate(
        [((g(1), g(1)), (g(0), g(0))), zm], [zp, zm]))
    case("refuse_float_entry", lambda: storage_certificate(
        [((((0.5, 0)), ZERO), (ZERO, ZERO)), ident(2)], [zp, zm]))
    case("refuse_zero_ray", lambda: transition(((0, 0), (0, 0)), ((1, 0), (0, 0))))
    case("refuse_empty_family", lambda: cloning_witness([]))
    case("refuse_fidelity_parameters", lambda: cloning_fidelity(1, 1, 2))
    case("refuse_fidelity_float", lambda: cloning_fidelity(2.0, 1, 2))
    case("refuse_irrational_axis", lambda: axis_projectors(Fraction(1, 2), Fraction(1, 2)))
    return cases


def run_cases():
    results = []
    for name, fn in _valid_cases():
        try:
            ok = bool(fn())
            detail = "accepted" if ok else "valid control returned the wrong value"
        except Refusal as exc:
            ok, detail = False, f"valid control refused: {exc}"
        results.append({"case": name, "kind": "valid", "ok": ok, "detail": detail})
    for name, fn in _refusal_cases():
        try:
            fn()
            ok, detail = False, "adversarial control was accepted"
        except Refusal as exc:
            ok, detail = True, f"refused: {exc}"
        results.append({"case": name, "kind": "refusal", "ok": ok, "detail": detail})
    return results


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--json", action="store_true")
    args = ap.parse_args(argv)
    results = run_cases()
    if args.json:
        print(json.dumps(results, indent=2))
    else:
        for r in results:
            print(f"{'OK  ' if r['ok'] else 'FAIL'} {r['kind']:8s} {r['case']}: {r['detail']}")
    return 0 if all(r["ok"] for r in results) else 1


if __name__ == "__main__":
    sys.exit(main())
