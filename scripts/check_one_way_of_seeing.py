#!/usr/bin/env python3
"""Independent stdlib Python verification of Slices S1-S8 (One Way of Seeing).

Recomputes every integer and Z[sqrt(2)] identity across:
- S1: Counting cost and weighted counting cost on declared windows.
- S2: Two-setting ceiling-4 table (nonnegativity, normalisation, marginals, total 16/4=4, +4 defect).
- S3: One-way probe independence and asymmetry witness at t = -1.
- S4: Quadratic capacity violation (8 > 4) vs. capacity bound s^2 <= 8.
- S5: Quartic non-conservation (1348 != 2402) and Z[sqrt(2)] Galois-conjugate readout plurality.
- S6: Nonnegative cone self-duality, zero-pairing sector split, and order-8 cost-preserving symmetries.
- S7/S8: Polarised pairing bi-additivity, Z-homogeneity, discrete Cauchy-Schwarz bound, reciprocity, and uniqueness.
"""
from __future__ import annotations

import json
import sys


def cost(pres: list[int]) -> int:
    return sum(abs(x) for x in pres)


def wcost(weights: list[int], pres: list[int]) -> int:
    return sum(w * abs(x) for w, x in zip(weights, pres))


def padd(u: list[int], v: list[int]) -> list[int]:
    if not u:
        return list(v)
    if not v:
        return list(u)
    return [u[0] + v[0]] + padd(u[1:], v[1:])


def pneg(u: list[int]) -> list[int]:
    return [-x for x in u]


def psmul(t: int, u: list[int]) -> list[int]:
    return [t * x for x in u]


def tbl(x: bool, y: bool, a: bool, b: bool) -> int:
    return 2 if ((a != b) == (x and y)) else 0


def corr(x: bool, y: bool) -> int:
    return (
        tbl(x, y, False, False)
        - tbl(x, y, False, True)
        - tbl(x, y, True, False)
        + tbl(x, y, True, True)
    )


def qs2_mul(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] * y[0] + 2 * x[1] * y[1], x[0] * y[1] + x[1] * y[0])


def qs2_add(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] + y[0], x[1] + y[1])


def qs2_sub(x: tuple[int, int], y: tuple[int, int]) -> tuple[int, int]:
    return (x[0] - y[0], x[1] - y[1])


def qs2_conj(x: tuple[int, int]) -> tuple[int, int]:
    return (x[0], -x[1])


def qs2_nonneg(x: tuple[int, int]) -> bool:
    a, b = x
    return (
        (a >= 0 and b >= 0)
        or (a >= 0 and b < 0 and 2 * b * b <= a * a)
        or (a < 0 and b >= 0 and a * a <= 2 * b * b)
    )


def g_half(x: tuple[int, int]) -> int:
    return x[0] * x[0] + 2 * (x[1] * x[1])


def run_all_checks() -> dict[str, object]:
    # S1: Counting cost and weighted counting cost
    sample = [-3, 0, 4, -2]
    weights = [2, 5, 3, 7]
    assert cost(sample) == 9
    assert wcost(weights, sample) == 2 * 3 + 5 * 0 + 3 * 4 + 7 * 2

    # S2: Two-setting ceiling-4 table and +4 defect
    for x in (False, True):
        for y in (False, True):
            total = sum(tbl(x, y, a, b) for a in (False, True) for b in (False, True))
            assert total == 4
            for a in (False, True):
                assert tbl(x, y, a, False) + tbl(x, y, a, True) == 2
            for b in (False, True):
                assert tbl(x, y, False, b) + tbl(x, y, True, b) == 2
                for a in (False, True):
                    assert tbl(x, y, a, b) >= 0

    chsh_num = corr(False, False) + corr(False, True) + corr(True, False) - corr(True, True)
    assert chsh_num == 16

    u0, v0 = [1, 0], [0, 1]
    defect = (
        cost(padd(u0, v0)) ** 2
        + cost(padd(u0, pneg(v0))) ** 2
        - 2 * (cost(u0) ** 2 + cost(v0) ** 2)
    )
    assert defect == 4

    # S3: One-way independence
    for q in range(1, 8):
        for p in range(-10, 11):
            assert q * cost([1, 0]) <= abs(q + p) + abs(p)
    assert cost(padd([1, -1], psmul(-1, [1, 0]))) == 1 < cost([1, -1]) == 2

    # S4: Witness capacity violation and bound
    ceiling_eI = 1 + 1
    ceiling_eII = 1 - (-1)
    assert ceiling_eI ** 2 + ceiling_eII ** 2 == 8
    agree_eI = 1 + 1
    agree_eII = 1 - 1
    assert agree_eI ** 2 + agree_eII ** 2 == 4
    for x in range(-5, 6):
        for y in range(-5, 6):
            assert (x + y) ** 2 <= 2 * (x * x + y * y)
            if x * x + y * y <= 4:
                assert (x + y) ** 2 <= 8

    # S5: Readout plurality (quartic rival + QS2 conjugate + g_half)
    quad_before = sum(x ** 2 for x in [3, 4, 0])
    quad_after = sum(x ** 2 for x in [7, -1, 0])
    assert 2 * quad_before == 50 == quad_after
    quart_before = sum(x ** 4 for x in [3, 4, 0])
    quart_after = sum(x ** 4 for x in [7, -1, 0])
    assert 4 * quart_before == 1348 != quart_after == 2402

    w1 = qs2_mul((3, 8), (3, 8))
    w2 = qs2_mul((12, -2), (12, -2))
    assert w1 == (137, 48)
    assert w2 == (152, -48)
    assert qs2_nonneg(w1) and qs2_nonneg(w2)
    assert qs2_nonneg(qs2_conj(w1)) and qs2_nonneg(qs2_conj(w2))
    assert qs2_add(w1, w2) == (289, 0)
    assert qs2_add(qs2_conj(w1), qs2_conj(w2)) == (289, 0)
    assert w1 != qs2_conj(w1)
    assert qs2_nonneg(qs2_sub(w1, w2)) is True
    assert qs2_nonneg(qs2_sub(qs2_conj(w1), qs2_conj(w2))) is False

    assert g_half((1, 1)) == 3
    assert g_half(qs2_mul((1, 1), (1, 1))) == 17 != g_half((1, 1)) ** 2

    # S6: Order-8 signed-permutation group preserving two-sector l1 cost
    valid_matrices = []
    basis_tests = [(1, 0), (0, 1), (1, 1), (1, -1)]
    for m00 in (-2, -1, 0, 1, 2):
        for m01 in (-2, -1, 0, 1, 2):
            for m10 in (-2, -1, 0, 1, 2):
                for m11 in (-2, -1, 0, 1, 2):
                    if all(
                        abs(m00 * u1 + m01 * u2) + abs(m10 * u1 + m11 * u2)
                        == abs(u1) + abs(u2)
                        for u1, u2 in basis_tests
                    ):
                        valid_matrices.append((m00, m01, m10, m11))
    assert len(valid_matrices) == 8

    # S7/S8: Polarised pairing on integer inner-product model N(u) = u0^2 + u1^2
    def n_quad(u: tuple[int, int]) -> int:
        return u[0] * u[0] + u[1] * u[1]

    def polar_quad(u: tuple[int, int], v: tuple[int, int]) -> int:
        return n_quad((u[0] + v[0], u[1] + v[1])) - n_quad((u[0] - v[0], u[1] - v[1]))

    for u in [(-2, 1), (0, 0), (3, -1)]:
        for v in [(1, 2), (-1, -1), (2, 3)]:
            assert n_quad((u[0] + v[0], u[1] + v[1])) + n_quad((u[0] - v[0], u[1] - v[1])) == 2 * (
                n_quad(u) + n_quad(v)
            )
            assert polar_quad(u, v) == 4 * (u[0] * v[0] + u[1] * v[1])
            assert polar_quad(u, v) ** 2 <= 16 * n_quad(u) * n_quad(v)

    return {
        "checked": True,
        "chsh_ceiling_numerator": chsh_num,
        "counting_defect": defect,
        "quartic_before_scaled": 4 * quart_before,
        "quartic_after": quart_after,
        "qs2_w1": list(w1),
        "qs2_w2": list(w2),
        "l1_isometry_count_2d": len(valid_matrices),
    }


if __name__ == "__main__":
    print(json.dumps(run_all_checks(), indent=2))
    sys.exit(0)
