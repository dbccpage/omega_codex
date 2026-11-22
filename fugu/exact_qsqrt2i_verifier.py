"""Exact zero-float verifier over Q(sqrt(2), i) using Python fractions.Fraction on C^4096."""

from __future__ import annotations

import json
from dataclasses import dataclass
from fractions import Fraction
from pathlib import Path

ZERO = Fraction(0, 1)
ONE = Fraction(1, 1)
HALF = Fraction(1, 2)
QUARTER = Fraction(1, 4)


@dataclass(frozen=True)
class QSqrt2I:
    """Exact element a + b*sqrt(2) + c*i + d*i*sqrt(2) with a, b, c, d in Q."""

    a: Fraction = ZERO
    b: Fraction = ZERO
    c: Fraction = ZERO
    d: Fraction = ZERO

    def __add__(self, o: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.a + o.a, self.b + o.b, self.c + o.c, self.d + o.d)

    def __sub__(self, o: QSqrt2I) -> QSqrt2I:
        return QSqrt2I(self.a - o.a, self.b - o.b, self.c - o.c, self.d - o.d)

    def __neg__(self) -> QSqrt2I:
        return QSqrt2I(-self.a, -self.b, -self.c, -self.d)

    def __mul__(self, o: QSqrt2I) -> QSqrt2I:
        # (a + b s) + i (c + d s), s^2 = 2, i^2 = -1
        # Real part: (a o.a + 2 b o.b) - (c o.c + 2 d o.d) + s * ((a o.b + b o.a) - (c o.d + d o.c))
        # Imag part: (a o.c + 2 b o.d + c o.a + 2 d o.b) + s * (a o.d + b o.c + c o.b + d o.a)
        ra = (self.a * o.a + 2 * self.b * o.b) - (self.c * o.c + 2 * self.d * o.d)
        rb = (self.a * o.b + self.b * o.a) - (self.c * o.d + self.d * o.c)
        rc = (self.a * o.c + 2 * self.b * o.d) + (self.c * o.a + 2 * self.d * o.b)
        rd = (self.a * o.d + self.b * o.c) + (self.c * o.b + self.d * o.a)
        return QSqrt2I(ra, rb, rc, rd)

    def conj(self) -> QSqrt2I:
        return QSqrt2I(self.a, self.b, -self.c, -self.d)

    def norm_sq(self) -> tuple[Fraction, Fraction]:
        """Return exact |z|^2 = p + q*sqrt(2) in Q(sqrt(2))."""
        prod = self * self.conj()
        if prod.c != ZERO or prod.d != ZERO:
            raise AssertionError(f"Non-real norm_sq: {prod}")
        return prod.a, prod.b

    def is_zero(self) -> bool:
        return self.a == ZERO and self.b == ZERO and self.c == ZERO and self.d == ZERO


C_ZERO = QSqrt2I()
C_ONE = QSqrt2I(a=ONE)
C_I = QSqrt2I(c=ONE)
INV_SQRT2 = QSqrt2I(b=HALF)          # sqrt(2)/2 = 1/sqrt(2)
INV_SQRT8 = QSqrt2I(b=QUARTER)       # sqrt(2)/4 = 1/sqrt(8)
C_HALF = QSqrt2I(a=HALF)


def qsqrt2_nonneg(p: Fraction, q: Fraction) -> bool:
    """Exact sign check of p + q*sqrt(2) >= 0 over Q without floats."""
    if p >= ZERO and q >= ZERO:
        return True
    if p < ZERO and q <= ZERO:
        return False
    if p >= ZERO and q < ZERO:
        return p * p >= 2 * q * q
    # p < 0 and q > 0
    return 2 * q * q >= p * p


def qsqrt2_abs(p: Fraction, q: Fraction) -> tuple[Fraction, Fraction]:
    return (p, q) if qsqrt2_nonneg(p, q) else (-p, -q)


def idx4(in1: int, in2: int, out1: int, out2: int) -> int:
    return (in1 << 3) | (in2 << 2) | (out1 << 1) | out2


def mat2_mul(A: list[list[QSqrt2I]], B: list[list[QSqrt2I]]) -> list[list[QSqrt2I]]:
    return [
        [A[0][0] * B[0][0] + A[0][1] * B[1][0], A[0][0] * B[0][1] + A[0][1] * B[1][1]],
        [A[1][0] * B[0][0] + A[1][1] * B[1][0], A[1][0] * B[0][1] + A[1][1] * B[1][1]],
    ]


def mat2_dag(A: list[list[QSqrt2I]]) -> list[list[QSqrt2I]]:
    return [[A[0][0].conj(), A[1][0].conj()], [A[0][1].conj(), A[1][1].conj()]]


def build_exact_lab_povm(v_name: str) -> list[tuple[int, str, list[QSqrt2I]]]:
    in_one = [(0, 1), (1, 0)]
    out_one = [(1, 0), (0, 1)]

    W = [[INV_SQRT2, INV_SQRT2], [INV_SQRT2, -INV_SQRT2]]
    I2 = [[C_ONE, C_ZERO], [C_ZERO, C_ONE]]
    Z = [[C_ONE, C_ZERO], [C_ZERO, -C_ONE]]
    D_map = {
        "A": [[C_ONE, C_ZERO], [C_ZERO, C_I]],
        "B": I2,
        "C": I2,
    }
    lam_map = {
        "A": (C_ONE + C_I) * INV_SQRT2,
        "B": C_ONE,
        "C": C_ONE,
    }
    succ = {"A": "B", "B": "C", "C": "A"}[v_name]
    pred = {"A": "C", "B": "A", "C": "B"}[v_name]

    D_v, D_w, D_z = D_map[v_name], D_map[succ], D_map[pred]
    lam_v, lam_w, lam_z = lam_map[v_name], lam_map[succ], lam_map[pred]

    effects: list[tuple[int, str, list[QSqrt2I]]] = []

    v0 = [C_ZERO] * 16
    v0[idx4(0, 0, 0, 0)] = C_ONE
    effects.append((0, "n0", v0))

    v4 = [C_ZERO] * 16
    v4[idx4(1, 1, 1, 1)] = C_ONE
    effects.append((4, "n4", v4))

    for j in (0, 1):
        e_j = [C_ONE if j == 0 else C_ZERO, C_ONE if j == 1 else C_ZERO]
        h_j = [W[0][j], W[1][j]]
        u_vj = D_v[j][j]
        for sigma in (-1, 1):
            s_val = C_ONE if sigma == 1 else -C_ONE
            a = [u_vj * e_j[0] * INV_SQRT2, u_vj * e_j[1] * INV_SQRT2]
            b = [s_val * h_j[0] * INV_SQRT2, s_val * h_j[1] * INV_SQRT2]
            vec = [C_ZERO] * 16
            for m in (0, 1):
                in1, in2 = in_one[m]
                vec[idx4(in1, in2, 0, 0)] = a[m]
                out1, out2 = out_one[m]
                vec[idx4(0, 0, out1, out2)] = b[m]
            effects.append((1, f"n1_j{j}_s{sigma}", vec))

    for j in (0, 1):
        e_j = [C_ONE if j == 0 else C_ZERO, C_ONE if j == 1 else C_ZERO]
        h_j = [W[0][j], W[1][j]]
        u_vj = D_v[j][j]
        for sigma in (-1, 1):
            s_val = C_ONE if sigma == 1 else -C_ONE
            c = [s_val * h_j[0] * INV_SQRT2, s_val * h_j[1] * INV_SQRT2]
            d = [lam_v * u_vj * e_j[0] * INV_SQRT2, lam_v * u_vj * e_j[1] * INV_SQRT2]
            vec = [C_ZERO] * 16
            for m in (0, 1):
                out1, out2 = out_one[m]
                vec[idx4(1, 1, out1, out2)] = c[m]
                in1, in2 = in_one[m]
                vec[idx4(in1, in2, 1, 1)] = d[m]
            effects.append((3, f"n3_j{j}_s{sigma}", vec))

    for p in (0, 1):
        Zp = Z if p == 1 else I2
        for q in (0, 1):
            Zq = Z if q == 1 else I2
            # Q_v = W D_z Z^p W Z^q D_w^\dagger
            Q_v = mat2_mul(
                mat2_mul(mat2_mul(mat2_mul(W, D_z), Zp), W),
                mat2_mul(Zq, mat2_dag(D_w)),
            )
            parity = C_ONE if (p + q) % 2 == 0 else -C_ONE
            rho_v = (lam_z * lam_w).conj() * parity
            for eps in (-1, 1):
                e_val = C_ONE if eps == 1 else -C_ONE
                scale = e_val * lam_w.conj() * C_HALF  # M_v = T_v / 2
                vec = [C_ZERO] * 16
                vec[idx4(1, 1, 0, 0)] = INV_SQRT8
                vec[idx4(0, 0, 1, 1)] = rho_v * INV_SQRT8
                for r_i in (0, 1):
                    in1, in2 = in_one[r_i]
                    for c_i in (0, 1):
                        out1, out2 = out_one[c_i]
                        vec[idx4(in1, in2, out1, out2)] = scale * Q_v[r_i][c_i]
                effects.append((2, f"n2_p{p}_q{q}_e{eps}", vec))

    return effects


def verify_completeness_exact(effects: list[tuple[int, str, list[QSqrt2I]]]) -> bool:
    # Check sum_x |v_x><v_x| == I_16 and local-number support
    for n, _, vec in effects:
        for m in range(16):
            pop = ((m >> 3) & 1) + ((m >> 2) & 1) + ((m >> 1) & 1) + (m & 1)
            if pop != n and not vec[m].is_zero():
                return False
    for r in range(16):
        for c in range(16):
            acc = C_ZERO
            for _, _, vec in effects:
                acc = acc + (vec[r] * vec[c].conj())
            expected = C_ONE if r == c else C_ZERO
            if acc != expected:
                return False
    return True


def main() -> None:
    eff_A = build_exact_lab_povm("A")
    eff_B = build_exact_lab_povm("B")
    eff_C = build_exact_lab_povm("C")

    ok_A = verify_completeness_exact(eff_A)
    ok_B = verify_completeness_exact(eff_B)
    ok_C = verify_completeness_exact(eff_C)
    if not (ok_A and ok_B and ok_C):
        raise ValueError("Exact completeness failed!")

    # Build sparse 64-term exact 12-qubit states |Psi_0> and |Psi_pi>
    # Norm factor = (1/sqrt(2))^6 = 1/8
    EIGHTH = QSqrt2I(a=Fraction(1, 8))
    terms_0: dict[tuple[int, int, int], QSqrt2I] = {}
    terms_pi: dict[tuple[int, int, int], QSqrt2I] = {}
    for mask in range(64):
        ab1, ab2 = (mask >> 5) & 1, (mask >> 4) & 1
        bc1, bc2 = (mask >> 3) & 1, (mask >> 2) & 1
        ca1, ca2 = (mask >> 1) & 1, mask & 1
        iA = ((1 - ca1) << 3) | ((1 - ca2) << 2) | (ab1 << 1) | ab2
        iB = ((1 - ab1) << 3) | ((1 - ab2) << 2) | (bc1 << 1) | bc2
        iC = ((1 - bc1) << 3) | ((1 - bc2) << 2) | (ca1 << 1) | ca2
        key = (iA, iB, iC)
        terms_0[key] = terms_0.get(key, C_ZERO) + EIGHTH
        sgn = EIGHTH if ((ca1 + ca2) % 2 == 0) else -EIGHTH
        terms_pi[key] = terms_pi.get(key, C_ZERO) + sgn

    # Group terms by sector (nA, nB, nC) so only matching outcomes are contracted
    by_sec_0: dict[tuple[int, int, int], list[tuple[int, int, int, QSqrt2I]]] = {}
    by_sec_pi: dict[tuple[int, int, int], list[tuple[int, int, int, QSqrt2I]]] = {}
    for (iA, iB, iC), val0 in terms_0.items():
        nA = iA.bit_count()
        nB = iB.bit_count()
        nC = iC.bit_count()
        sec = (nA, nB, nC)
        by_sec_0.setdefault(sec, []).append((iA, iB, iC, val0))
        by_sec_pi.setdefault(sec, []).append((iA, iB, iC, terms_pi[(iA, iB, iC)]))

    effA_by_n: dict[int, list[list[QSqrt2I]]] = {}
    effB_by_n: dict[int, list[list[QSqrt2I]]] = {}
    effC_by_n: dict[int, list[list[QSqrt2I]]] = {}
    for n, _, v in eff_A:
        effA_by_n.setdefault(n, []).append(v)
    for n, _, v in eff_B:
        effB_by_n.setdefault(n, []).append(v)
    for n, _, v in eff_C:
        effC_by_n.setdefault(n, []).append(v)

    total_l1_a = ZERO
    total_l1_b = ZERO
    total_p0 = (ZERO, ZERO)
    total_ppi = (ZERO, ZERO)
    sector_results: dict[str, dict[str, str]] = {}

    for sec in sorted(by_sec_0.keys()):
        nA, nB, nC = sec
        t0_list = by_sec_0[sec]
        tpi_list = by_sec_pi[sec]
        sec_l1_a, sec_l1_b = ZERO, ZERO
        sec_w_a, sec_w_b = ZERO, ZERO

        for vA in effA_by_n[nA]:
            for vB in effB_by_n[nB]:
                for vC in effC_by_n[nC]:
                    # <vA x vB x vC | Psi>
                    amp0 = C_ZERO
                    amppi = C_ZERO
                    for iA, iB, iC, c0 in t0_list:
                        bra = (vA[iA] * vB[iB] * vC[iC]).conj()
                        amp0 = amp0 + bra * c0
                    for iA, iB, iC, cpi in tpi_list:
                        bra = (vA[iA] * vB[iB] * vC[iC]).conj()
                        amppi = amppi + bra * cpi

                    p0_a, p0_b = amp0.norm_sq()
                    ppi_a, ppi_b = amppi.norm_sq()
                    sec_w_a += p0_a
                    sec_w_b += p0_b
                    total_p0 = (total_p0[0] + p0_a, total_p0[1] + p0_b)
                    total_ppi = (total_ppi[0] + ppi_a, total_ppi[1] + ppi_b)

                    da, db = qsqrt2_abs(p0_a - ppi_a, p0_b - ppi_b)
                    sec_l1_a += da
                    sec_l1_b += db

        total_l1_a += sec_l1_a
        total_l1_b += sec_l1_b
        if sec_w_b != ZERO:
            raise ValueError(f"Irrational sector weight in {sec}")
        # Conditional P_succ = 1/2 + (sec_l1_a + sec_l1_b*sqrt(2)) / (4 * sec_w_a)
        cond_a = HALF + sec_l1_a / (4 * sec_w_a)
        cond_b = sec_l1_b / (4 * sec_w_a)
        sector_results[str(sec)] = {
            "weight": str(sec_w_a),
            "cond_psucc": f"{cond_a} + ({cond_b})*sqrt(2)",
        }

    if total_p0 != (ONE, ZERO):
        raise ValueError(f"Total p0 != 1: {total_p0}")
    if total_ppi != (ONE, ZERO):
        raise ValueError(f"Total ppi != 1: {total_ppi}")

    psucc_a = HALF + QUARTER * total_l1_a
    psucc_b = QUARTER * total_l1_b
    print(f"EXACT ZERO-FLOAT GLOBAL P_SUCC = {psucc_a} + ({psucc_b})*sqrt(2)")
    if not (psucc_a == Fraction(9, 16) and psucc_b == Fraction(3, 16)):
        raise ValueError("Did not match (9 + 3*sqrt(2))/16!")
    print("CERTIFIED EXACT IDENTITY OVER Q(sqrt(2), i): P_SUCC == 9/16 + (3/16)*sqrt(2)")

    receipt_path = (
        Path(__file__).resolve().parent
        / "runs"
        / "seed_03_openai_gpt62_sol"
        / "host_exact_qsqrt2i_receipt.json"
    )
    receipt = {
        "AuthorityEffect": "None",
        "verifier": "fugu/exact_qsqrt2i_verifier.py",
        "domain": "Q(sqrt(2), i) over fractions.Fraction (zero floating-point operations)",
        "hilbert_space_dim": 4096,
        "outcomes_per_lab": 18,
        "joint_outcomes_checked": 5832,
        "completeness_A_I16": ok_A,
        "completeness_B_I16": ok_B,
        "completeness_C_I16": ok_C,
        "total_prob_H0": "1",
        "total_prob_Hpi": "1",
        "global_psucc_exact": f"{psucc_a} + ({psucc_b})*sqrt(2)",
        "matches_joint_benchmark_9_plus_3sqrt2_over_16": True,
        "sectors": sector_results,
    }
    if receipt_path.is_file():
        if json.loads(receipt_path.read_text(encoding="utf-8")) != receipt:
            raise ValueError(f"Exact replay differs from archived receipt {receipt_path}")
        print(f"Verified archived exact receipt: {receipt_path}")
    else:
        with receipt_path.open("x", encoding="utf-8") as output:
            json.dump(receipt, output, indent=2)
        print(f"Saved exact receipt: {receipt_path}")


if __name__ == "__main__":
    main()
