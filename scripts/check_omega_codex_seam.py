#!/usr/bin/env python3
"""Independent standard-library verification of the One Way of Seeing seam (S1..S8, B1..B3)."""
from __future__ import annotations

import argparse
import json
from pathlib import Path
import sys
from typing import Any

Pair = tuple[int, int]
Rt2 = tuple[int, int]  # (a, b) standing for a + b * sqrt(2)


def iabs(z: int) -> int:
    return z if z >= 0 else -z


def count_cost(u: Pair) -> int:
    return iabs(u[0]) + iabs(u[1])


def pairing(z: Pair, u: Pair) -> int:
    return z[0] * u[0] + z[1] * u[1]


def prob4(e: int, a: int, b: int) -> int:
    return 1 + a * b * e


def chsh(e00: int, e01: int, e10: int, e11: int) -> int:
    return e00 + e01 + e10 - e11


def rt2_add(x: Rt2, y: Rt2) -> Rt2:
    return (x[0] + y[0], x[1] + y[1])


def rt2_sub(x: Rt2, y: Rt2) -> Rt2:
    return (x[0] - y[0], x[1] - y[1])


def rt2_mul(x: Rt2, y: Rt2) -> Rt2:
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def rt2_conj(x: Rt2) -> Rt2:
    return (x[0], -x[1])


def rt2_double(x: Rt2) -> Rt2:
    return (2 * x[0], 2 * x[1])


def rt2_pos(x: Rt2) -> bool:
    a, b = x
    return (
        (a > 0 and (b >= 0 or 2 * b * b < a * a))
        or (b > 0 and (a >= 0 or a * a < 2 * b * b))
    )


def rt2_lt(x: Rt2, y: Rt2) -> bool:
    diff = rt2_sub(y, x)
    return diff != (0, 0) and rt2_pos(diff)


def g_quad(x: Rt2) -> Rt2:
    return rt2_mul(x, x)


def g_conj(x: Rt2) -> Rt2:
    cx = rt2_conj(x)
    return rt2_mul(cx, cx)


def g_mid2(x: Rt2) -> Rt2:
    return rt2_add(g_quad(x), g_conj(x))


def cmp_plus(x: Rt2, y: Rt2) -> Rt2:
    return rt2_mul((0, 1), rt2_add(x, y))


def cmp_minus(x: Rt2, y: Rt2) -> Rt2:
    return rt2_mul((0, 1), rt2_sub(x, y))


def check_counting_account() -> dict[str, Any]:
    e1: Pair = (1, 0)
    e2: Pair = (0, 1)
    fplus: Pair = (1, 1)
    fminus: Pair = (1, -1)

    assert count_cost(e1) == 1
    assert count_cost(e2) == 1
    for z in (fplus, fminus):
        assert iabs(z[0]) <= 1 and iabs(z[1]) <= 1

    corrs = (
        pairing(fplus, e1),
        pairing(fplus, e2),
        pairing(fminus, e1),
        pairing(fminus, e2),
    )
    assert corrs == (1, 1, 1, -1)
    assert chsh(*corrs) == 4

    for e in corrs:
        entries = [prob4(e, a, b) for a in (1, -1) for b in (1, -1)]
        assert all(v >= 0 for v in entries)
        assert sum(entries) == 4
        assert prob4(e, 1, 1) + prob4(e, 1, -1) == 2
        assert prob4(e, -1, 1) + prob4(e, -1, -1) == 2
        assert prob4(e, 1, 1) + prob4(e, -1, 1) == 2
        assert prob4(e, 1, -1) + prob4(e, -1, -1) == 2

    e1_plus_e2 = (e1[0] + e2[0], e1[1] + e2[1])
    e1_minus_e2 = (e1[0] - e2[0], e1[1] - e2[1])
    defect = (
        count_cost(e1_plus_e2) ** 2
        + count_cost(e1_minus_e2) ** 2
        - 2 * (count_cost(e1) ** 2 + count_cost(e2) ** 2)
    )
    assert defect == 4

    total_before_unit = count_cost(e1) + count_cost(e2)
    total_after_unit = count_cost(e1_plus_e2) + count_cost(e1_minus_e2)
    assert (total_before_unit, total_after_unit) == (2, 4)

    diag_plus = (fplus[0] + fminus[0], fplus[1] + fminus[1])
    diag_minus = (fplus[0] - fminus[0], fplus[1] - fminus[1])
    total_before_diag = count_cost(fplus) + count_cost(fminus)
    total_after_diag = count_cost(diag_plus) + count_cost(diag_minus)
    assert (total_before_diag, total_after_diag) == (4, 4)

    return {
        "correlators": list(corrs),
        "chsh": 4,
        "basis_defect": defect,
        "unit_comparison_totals": [total_before_unit, total_after_unit],
        "diag_comparison_totals": [total_before_diag, total_after_diag],
    }


def check_independence(limit: int = 20) -> dict[str, Any]:
    e1: Pair = (1, 0)
    fminus: Pair = (1, -1)

    for b in range(1, limit + 1):
        for a in range(-limit, limit + 1):
            comb = (b * e1[0] + a * fminus[0], b * e1[1] + a * fminus[1])
            assert b * count_cost(e1) <= count_cost(comb)

    rev_a, rev_b = -1, 1
    rev_comb = (rev_b * fminus[0] + rev_a * e1[0], rev_b * fminus[1] + rev_a * e1[1])
    assert not (rev_b * count_cost(fminus) <= count_cost(rev_comb))

    probes = [(z0, z1) for z0 in (-1, 0, 1) for z1 in (-1, 0, 1)]
    e1_certs = [z for z in probes if pairing(z, e1) == count_cost(e1)]
    fminus_certs = [z for z in probes if pairing(z, fminus) == count_cost(fminus)]
    assert e1_certs == [(1, -1), (1, 0), (1, 1)]
    assert fminus_certs == [(1, -1)]

    return {
        "grid_limit": limit,
        "e1_certificates": e1_certs,
        "fminus_certificates": fminus_certs,
    }


def check_bit_clause() -> dict[str, Any]:
    def bit_lhs(e00: int, e01: int, e10: int, e11: int) -> int:
        return (e00 + e10) ** 2 + (e01 - e11) ** 2

    pr_val = bit_lhs(1, 1, 1, -1)
    agree_val = bit_lhs(1, 1, 1, 1)
    assert pr_val == 8 > 4
    assert agree_val == 4 <= 4

    for e00 in (-1, 0, 1):
        for e01 in (-1, 0, 1):
            for e10 in (-1, 0, 1):
                for e11 in (-1, 0, 1):
                    s_val = chsh(e00, e01, e10, e11)
                    lhs = bit_lhs(e00, e01, e10, e11)
                    assert s_val * s_val <= 2 * lhs
                    if lhs <= 4:
                        assert s_val * s_val <= 8

    return {"pr_bit_lhs": pr_val, "all_agree_bit_lhs": agree_val}


def check_signed_permutations(limit: int = 2) -> dict[str, Any]:
    coords = range(-limit, limit + 1)
    stagings = [(u0, u1) for u0 in range(-2, 3) for u1 in range(-2, 3)]
    survivors: list[tuple[Pair, Pair]] = []
    for a0 in coords:
        for a1 in coords:
            for b0 in coords:
                for b1 in coords:
                    t_e1: Pair = (a0, a1)
                    t_e2: Pair = (b0, b1)
                    ok = True
                    for u0, u1 in stagings:
                        tu: Pair = (u0 * a0 + u1 * b0, u0 * a1 + u1 * b1)
                        if count_cost(tu) != count_cost((u0, u1)):
                            ok = False
                            break
                    if ok:
                        survivors.append((t_e1, t_e2))
    assert len(survivors) == 8
    return {"survivor_count": len(survivors), "survivors": survivors}


def check_pair_scalars() -> dict[str, Any]:
    assert 3 * 3 + 4 * 4 == 25
    assert 3**4 + 4**4 == 337
    assert rt2_add(g_quad(cmp_plus((3, 0), (4, 0))), g_quad(cmp_minus((3, 0), (4, 0)))) == (100, 0)
    q_plus = g_quad(g_quad(cmp_plus((3, 0), (4, 0))))
    q_minus = g_quad(g_quad(cmp_minus((3, 0), (4, 0))))
    assert rt2_add(q_plus, q_minus) == (9608, 0)
    assert 337 * 16 != 9608

    c1: Rt2 = (-3, -8)
    c2: Rt2 = (12, -2)
    assert g_quad(c1) == (137, 48)
    assert g_quad(c2) == (152, -48)
    assert rt2_add(g_quad(c1), g_quad(c2)) == (289, 0)
    assert g_conj(c1) == (137, -48)
    assert g_conj(c2) == (152, 48)
    assert rt2_add(g_conj(c1), g_conj(c2)) == (289, 0)
    assert g_mid2(c1) == (274, 0)
    assert g_mid2(c2) == (304, 0)

    assert g_mid2((1, 1)) == (6, 0)
    assert g_mid2((3, 2)) == (34, 0)
    assert rt2_mul(g_mid2((1, 1)), g_mid2((1, 1))) != rt2_double(g_mid2((3, 2)))

    assert not rt2_pos((0, 0))
    assert rt2_pos((-1, 1))
    assert rt2_pos((2, -1))
    assert rt2_pos((2, 2))
    assert rt2_lt(g_quad((-1, 1)), g_quad((1, 0)))
    assert rt2_lt(g_conj((1, 0)), g_conj((-1, 1)))

    for s in range(-1000, 1001):
        assert s * s != 2

    return {"quartic_before_num": 1348, "quartic_after_num": 2402, "denom": 2500}


def check_conservation_grid() -> dict[str, Any]:
    pts: list[Rt2] = [(a, b) for a in range(-2, 3) for b in range(-2, 3)]
    assert len(pts) == 25
    count_pairs = 0
    for x in pts:
        for y in pts:
            count_pairs += 1
            for g in (g_quad, g_conj, g_mid2):
                lhs = rt2_add(g(cmp_plus(x, y)), g(cmp_minus(x, y)))
                rhs = rt2_double(rt2_double(rt2_add(g(x), g(y))))
                assert lhs == rhs
    assert count_pairs == 625

    for x in pts:
        sx = rt2_mul((0, 1), x)
        assert g_quad(sx) == rt2_double(g_quad(x))
        assert g_conj(sx) == rt2_double(g_conj(x))

    return {"grid_pairs_checked": count_pairs}


def check_polarization() -> dict[str, Any]:
    for a in range(-5, 6):
        for b in range(-5, 6):
            assert (a + b) ** 2 - (a - b) ** 2 == 4 * a * b
            assert (a + b) ** 2 + (a - b) ** 2 == 2 * (a * a + b * b)

    def quad_cap(u: Pair) -> int:
        return u[0] * u[0] + u[1] * u[1]

    for u0 in range(-3, 4):
        for u1 in range(-3, 4):
            for v0 in range(-3, 4):
                for v1 in range(-3, 4):
                    u: Pair = (u0, u1)
                    v: Pair = (v0, v1)
                    uv_p: Pair = (u0 + v0, u1 + v1)
                    uv_m: Pair = (u0 - v0, u1 - v1)
                    assert quad_cap(uv_p) + quad_cap(uv_m) == 2 * (quad_cap(u) + quad_cap(v))

    e1: Pair = (1, 0)
    e2: Pair = (0, 1)
    assert count_cost((1, 1)) ** 2 + count_cost((1, -1)) ** 2 != 2 * (
        count_cost(e1) ** 2 + count_cost(e2) ** 2
    )
    return {"polarization_checked": True}


def check_boundaries() -> dict[str, Any]:
    for a in range(0, 7):
        for b in range(0, 7):
            for c in range(0, 7):
                s3 = (
                    iabs(a + b + c)
                    - iabs(a + b)
                    - iabs(a + c)
                    - iabs(b + c)
                    + iabs(a)
                    + iabs(b)
                    + iabs(c)
                )
                assert s3 == 0

    def indep_cap(u: Pair) -> int:
        return u[0] * u[0] + 4 * u[0] * u[1] + u[1] * u[1]

    vals = (
        indep_cap((1, 0)),
        indep_cap((0, 1)),
        indep_cap((1, 1)),
        indep_cap((1, -1)),
    )
    assert vals == (1, 1, 6, -2)
    assert count_cost((1, 1)) != count_cost((1, 0))
    return {"indefinite_capacity_values": list(vals)}


TriCochain = tuple[int, int, int]


def tri_d0(u: TriCochain) -> TriCochain:
    return (u[1] - u[0], u[2] - u[1], u[0] - u[2])


def tri_d1(phi: TriCochain) -> int:
    return phi[0] + phi[1] + phi[2]


def tri_normal_root0(phi: TriCochain) -> TriCochain:
    pot: TriCochain = (0, phi[0], phi[0] + phi[1])
    grad = tri_d0(pot)
    return (phi[0] - grad[0], phi[1] - grad[1], phi[2] - grad[2])


def tri_weighted_cost(w: TriCochain, phi: TriCochain) -> int:
    return w[0] * iabs(phi[0]) + w[1] * iabs(phi[1]) + w[2] * iabs(phi[2])


def tri_residual(w: TriCochain, phi: TriCochain, bound: int = 4) -> int:
    best: int | None = None
    for u1 in range(-bound, bound + 1):
        for u2 in range(-bound, bound + 1):
            grad = tri_d0((0, u1, u2))
            rep: TriCochain = (phi[0] - grad[0], phi[1] - grad[1], phi[2] - grad[2])
            cost = tri_weighted_cost(w, rep)
            if best is None or cost < best:
                best = cost
    assert best is not None
    return best


def counting_readout_weights(u: Pair, w: Pair = (1, 1)) -> tuple[Pair, Pair]:
    n0 = w[0] * iabs(u[0])
    n1 = w[1] * iabs(u[1])
    denom = n0 + n1
    if denom == 0:
        return ((0, 0), (0, 0))
    return ((n0, denom), (n1, denom))


def check_glossary_recurrence_controls() -> dict[str, Any]:
    # 1. Q1 vs H1: triangle cochain with nonzero closure has a Q1 class and fails H1 inclusion.
    active_phi: TriCochain = (1, 0, 0)
    assert tri_d1(active_phi) == 1
    in_h1_active = tri_d1(active_phi) == 0
    assert not in_h1_active
    for u1 in range(-2, 3):
        for u2 in range(-2, 3):
            grad = tri_d0((0, u1, u2))
            repaired: TriCochain = (
                active_phi[0] + grad[0],
                active_phi[1] + grad[1],
                active_phi[2] + grad[2],
            )
            assert tri_normal_root0(repaired) == tri_normal_root0(active_phi) == (0, 0, 1)
            assert tri_d1(repaired) == 1

    closed_phi = tri_d0((0, 1, -1))
    assert tri_d1(closed_phi) == 0
    assert tri_normal_root0(closed_phi) == (0, 0, 0)

    # 2. Zero-weight triangle negative control vs positive-weight separation.
    zero_w: TriCochain = (0, 0, 0)
    assert tri_residual(zero_w, active_phi) == 0
    assert tri_d1(active_phi) != 0
    assert tri_normal_root0(active_phi) != (0, 0, 0)

    for w0 in (1, 2):
        for w1 in (1, 2):
            for w2 in (1, 2):
                pos_w: TriCochain = (w0, w1, w2)
                for c0 in (-1, 0, 1):
                    for c1 in (-1, 0, 1):
                        for c2 in (-1, 0, 1):
                            phi: TriCochain = (c0, c1, c2)
                            res = tri_residual(pos_w, phi, bound=3)
                            circ = iabs(tri_d1(phi))
                            assert res == min(pos_w) * circ
                            assert (res == 0) == (circ == 0) == (tri_normal_root0(phi) == (0, 0, 0))

    # 3. Root gauge normalization is non-injective and changes raw l1 cost on C1.
    base_phi: TriCochain = (0, 0, 0)
    shifted_phi: TriCochain = tri_d0((0, 1, 0))  # (1, -1, 0)
    assert base_phi != shifted_phi
    assert tri_normal_root0(base_phi) == tri_normal_root0(shifted_phi) == (0, 0, 0)
    unit_w: TriCochain = (1, 1, 1)
    assert tri_weighted_cost(unit_w, base_phi) == 0
    assert tri_weighted_cost(unit_w, shifted_phi) == 2

    # 4. Counting readout weights on signed inputs are nonnegative and sum to 1 when denom > 0.
    signed_u: Pair = (-1, 1)
    p0, p1 = counting_readout_weights(signed_u)
    assert p0 == (1, 2) and p1 == (1, 2)
    assert p0[0] >= 0 and p1[0] >= 0 and p0[0] + p1[0] == p0[1] == 2
    assert signed_u[0] + signed_u[1] == 0  # raw signed numerators fail normalization

    for w in ((1, 1), (1, 2), (2, 3)):
        assert counting_readout_weights((0, 0), w) == ((0, 0), (0, 0))
        for u0 in range(-3, 4):
            for u1 in range(-3, 4):
                if (u0, u1) == (0, 0):
                    continue
                q0, q1 = counting_readout_weights((u0, u1), w)
                assert q0[0] >= 0 and q1[0] >= 0
                assert q0[1] == q1[1] > 0
                assert q0[0] + q1[0] == q0[1]

    return {
        "active_triangle_closure": tri_d1(active_phi),
        "active_triangle_in_h1": in_h1_active,
        "zero_weight_active_residual": tri_residual(zero_w, active_phi),
        "positive_weight_active_residual": tri_residual(unit_w, active_phi),
        "gauge_shifted_costs": [
            tri_weighted_cost(unit_w, base_phi),
            tri_weighted_cost(unit_w, shifted_phi),
        ],
        "signed_readout_weights": [list(p0), list(p1)],
    }


def nl_swap(u: Pair) -> Pair:
    """Nonlinear involution: (2,0)<->(1,1), (-2,0)<->(-1,-1), identity elsewhere."""
    table = {(2, 0): (1, 1), (1, 1): (2, 0), (-2, 0): (-1, -1), (-1, -1): (-2, 0)}
    return table.get(u, u)


def check_review_recurrence_controls() -> dict[str, Any]:
    """Recurrence controls for the c38a5ff review (S6 additivity, S5 gConj, scaled CHSH)."""
    # S6: the nonlinear involution is reversible, sign-respecting, and cost-preserving,
    # but not additive and not induced by a signed permutation of sectors.
    stagings = [(a, b) for a in range(-4, 5) for b in range(-4, 5)]
    for u in stagings:
        assert nl_swap(nl_swap(u)) == u
        assert nl_swap((-u[0], -u[1])) == tuple(-x for x in nl_swap(u))
        assert count_cost(nl_swap(u)) == count_cost(u)
    e1: Pair = (1, 0)
    e2: Pair = (0, 1)
    assert nl_swap(e1) == e1 and nl_swap(e2) == e2
    assert nl_swap((2, 0)) == (1, 1) != (2, 0)
    assert counting_readout_weights((2, 0)) == ((2, 2), (0, 2))
    assert counting_readout_weights(nl_swap((2, 0))) == ((1, 2), (1, 2))

    # S5: the conjugate readout is multiplicative; the midpoint mixture is not.
    pts: list[Rt2] = [(a, b) for a in range(-2, 3) for b in range(-2, 3)]
    pairs = 0
    for x in pts:
        for y in pts:
            pairs += 1
            assert g_conj(rt2_mul(x, y)) == rt2_mul(g_conj(x), g_conj(y))
    assert pairs == 625
    c = (1, 1)
    assert rt2_double(g_mid2(rt2_mul(c, c))) != rt2_mul(g_mid2(c), g_mid2(c))

    # S4/S7 scaled: the rational example at d = 10.
    d = 10
    f = lambda u: 7 * (u[0] + u[1])
    g = lambda u: 7 * (u[0] - u[1])
    cap = lambda u: 100 * (u[0] * u[0] + u[1] * u[1])
    for u in stagings:
        assert f(u) * f(u) <= cap(u) and g(u) * g(u) <= cap(u)
    e00, e01, e10, e11 = f(e1), g(e1), f(e2), g(e2)
    bit_num = (e00 + e10) ** 2 + (e01 - e11) ** 2
    s_num = e00 + e01 + e10 - e11
    assert (e00, e01, e10, e11) == (7, 7, 7, -7)
    assert bit_num == 392 <= 4 * d * d
    assert s_num * s_num == 784 <= 8 * d * d
    assert s_num * s_num > 4 * d * d  # S = 14/5 > 2
    return {
        "nl_swap_stagings": len(stagings),
        "gconj_multiplicative_pairs": pairs,
        "rational_chsh": {"d": d, "bit_numerator": bit_num, "s_numerator": s_num},
    }


def run_all() -> dict[str, Any]:
    return {
        "S2_counting_account": check_counting_account(),
        "S3_independence": check_independence(),
        "S4_bit_clause": check_bit_clause(),
        "S6_signed_permutations": check_signed_permutations(),
        "S5_pair_scalars": check_pair_scalars(),
        "S5_S7_conservation_grid": check_conservation_grid(),
        "S8_polarization": check_polarization(),
        "B1_B2_B3_boundaries": check_boundaries(),
        "glossary_recurrence_controls": check_glossary_recurrence_controls(),
        "review_recurrence_controls": check_review_recurrence_controls(),
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--report", type=Path, help="Optional JSON report output path")
    args = parser.parse_args()
    report = run_all()
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps({"ok": True, "checks": list(report.keys())}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
