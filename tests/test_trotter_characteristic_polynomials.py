"""Unit tests for Trotter cochain response matrices and characteristic polynomials (DER-49).

Verifies dimension bounds, kernel nullity (4M - 1 zero modes), exact rational
characteristic polynomial roots matching Lean 4 (WitnessedDifference.TrotterCharPoly),
cyclic trace invariance, and word-reversal transpose laws on L=4 CAR Fock space (dimension 16).

AuthorityEffect: None.
"""
from __future__ import annotations

from fractions import Fraction
import importlib.util
from pathlib import Path
import re
import sys
import unittest

ROOT = Path(__file__).resolve().parents[1]
spec = importlib.util.spec_from_file_location(
    "trotter_characteristic_polynomials",
    ROOT / "scripts" / "trotter_characteristic_polynomials.py",
)
if spec is None or spec.loader is None:
    raise ImportError("Cannot locate scripts/trotter_characteristic_polynomials.py")
trotter = importlib.util.module_from_spec(spec)
spec.loader.exec_module(trotter)

# Also import forwarding shim
spec_shim = importlib.util.spec_from_file_location(
    "code_trotter_characteristic_polynomials",
    ROOT / "code" / "trotter_characteristic_polynomials.py",
)
if spec_shim is None or spec_shim.loader is None:
    raise ImportError("Cannot locate code/trotter_characteristic_polynomials.py")
trotter_shim = importlib.util.module_from_spec(spec_shim)
spec_shim.loader.exec_module(trotter_shim)

class TrotterCharacteristicPolynomialsTests(unittest.TestCase):
    """Test suite validating DER-49 response matrix, spectrum, and trace invariance."""

    def test_closed_form_m1_at_one_tenth(self) -> None:
        """Verify closed form for M=1 at r=1/10 against exact arithmetic."""
        r = Fraction(1, 10)
        val = trotter.closed_form_lambda_stag_m1(r)
        self.assertEqual(val, Fraction(-1, 706440))

    def test_closed_form_m2_at_one_tenth(self) -> None:
        """Verify closed form for M=2 at r=1/10 against exact arithmetic."""
        r = Fraction(1, 10)
        val = trotter.closed_form_lambda_stag_m2(r)
        self.assertEqual(val, Fraction(-35281, 90644998440))

    def test_closed_form_m3_at_one_tenth(self) -> None:
        """Verify closed form for M=3 at r=1/10 against exact arithmetic."""
        r = Fraction(1, 10)
        val = trotter.closed_form_lambda_stag_m3(r)
        self.assertEqual(val, Fraction(-12188547841, 55802492242070440))

    def test_staggered_negative_variance_decay(self) -> None:
        """Check monotonicity |m1| > |m2| > |m3| for staggered negative eigenvalues."""
        r = Fraction(1, 10)
        m1 = trotter.closed_form_lambda_stag_m1(r)
        m2 = trotter.closed_form_lambda_stag_m2(r)
        m3 = trotter.closed_form_lambda_stag_m3(r)
        self.assertLess(m1, Fraction(0))
        self.assertLess(m2, Fraction(0))
        self.assertLess(m3, Fraction(0))
        self.assertGreater(abs(m1), abs(m2))
        self.assertGreater(abs(m2), abs(m3))

    def test_exact_response_matrix_m1(self) -> None:
        """Test exact response matrix at M=1: dimension 8, 3 zero modes, and negative eigenvalue."""
        res = trotter.compute_exact_response_matrix(1, Fraction(1, 10))
        self.assertEqual(res["dim_G"], 8)
        self.assertEqual(res["zero_modes"], 3)  # 4M - 1 = 3
        self.assertEqual(res["negative_count"], 1)
        self.assertEqual(res["rayleigh_stag"], Fraction(-1, 706440))

    def test_exact_response_matrix_m2(self) -> None:
        """Test exact response matrix at M=2: dimension 16, 7 zero modes, and negative eigenvalue."""
        res = trotter.compute_exact_response_matrix(2, Fraction(1, 10))
        self.assertEqual(res["dim_G"], 16)
        self.assertEqual(res["zero_modes"], 7)  # 4M - 1 = 7
        self.assertEqual(res["negative_count"], 1)
        self.assertEqual(res["rayleigh_stag"], Fraction(-35281, 90644998440))

    def test_exact_response_matrix_m3(self) -> None:
        """Test exact response matrix at M=3: dimension 24, 11 zero modes, and negative eigenvalue."""
        res = trotter.compute_exact_response_matrix(3, Fraction(1, 10))
        self.assertEqual(res["dim_G"], 24)
        self.assertEqual(res["zero_modes"], 11)  # 4M - 1 = 11
        self.assertEqual(res["negative_count"], 1)
        self.assertEqual(res["rayleigh_stag"], Fraction(-12188547841, 55802492242070440))

    def test_exact_response_matrix_m4(self) -> None:
        """Test exact response matrix at M=4: dimension 32, 15 zero modes (4M - 1), and strictly 1 negative mode."""
        res = trotter.compute_exact_response_matrix(4, Fraction(1, 10))
        self.assertEqual(res["dim_G"], 32)
        self.assertEqual(res["zero_modes"], 15)  # 4M - 1 = 15
        self.assertEqual(res["negative_count"], 1)
        expected_rayleigh = Fraction(-14588472130734881, 95169874374532062745640)
        self.assertEqual(res["rayleigh_stag"], expected_rayleigh)

    def test_m1_roots_and_multiplicities_match_lean(self) -> None:
        """Check all declared roots of G^{(2)}_{4,1} against TrotterCharPoly.lean theorems."""
        res = trotter.compute_exact_response_matrix(1, Fraction(1, 10))
        G = res["matrix"]
        declared_roots = [
            (Fraction(0), 3),
            (Fraction(10, 21), 1),
            (Fraction(21, 40), 1),
            (Fraction(420, 841), 2),
            (Fraction(-1, 706440), 1),
        ]
        total_mult = 0
        for root_val, expected_mult in declared_roots:
            nullity = trotter.matrix_nullity_shift(G, root_val)
            self.assertEqual(nullity, expected_mult, f"Root {root_val} nullity mismatch")
            total_mult += nullity
        # Total degree theorem: 3 + 1 + 1 + 2 + 1 = 8
        self.assertEqual(total_mult, 8)

    def test_m2_roots_and_multiplicities_match_lean(self) -> None:
        """Check all declared roots of G^{(2)}_{4,2} against TrotterCharPoly.lean theorems."""
        res = trotter.compute_exact_response_matrix(2, Fraction(1, 10))
        G = res["matrix"]
        declared_roots = [
            (Fraction(0), 7),
            (Fraction(753995740, 755374987), 2),
            (Fraction(459740, 755374987), 2),
            (Fraction(2155649600, 2266124961), 1),
            (Fraction(1378420, 2266124961), 2),
            (Fraction(31724818747, 30214999480), 1),
            (Fraction(-35281, 90644998440), 1),
        ]
        total_mult = 0
        for root_val, expected_mult in declared_roots:
            nullity = trotter.matrix_nullity_shift(G, root_val)
            self.assertEqual(nullity, expected_mult, f"Root {root_val} nullity mismatch")
            total_mult += nullity
        # Total degree theorem: 7 + 2 + 2 + 1 + 2 + 1 + 1 = 16
        self.assertEqual(total_mult, 16)

    def test_m3_roots_and_multiplicities_match_lean(self) -> None:
        """Check all declared roots of G^{(2)}_{4,3} against TrotterCharPoly.lean theorems."""
        res = trotter.compute_exact_response_matrix(3, Fraction(1, 10))
        G = res["matrix"]
        declared_roots = [
            (Fraction(0), 11),
            (Fraction(34237411405230, 22869873869701), 2),
            (Fraction(18851893230, 22869873869701), 2),
            (Fraction(12576823230, 22869873869701), 4),
            (Fraction(6288467430, 22869873869701), 2),
            (Fraction(1440996427589221, 914794954788040), 1),
            (Fraction(1989754528644000, 1395062306051761), 1),
            (Fraction(-12188547841, 55802492242070440), 1),
        ]
        total_mult = 0
        for root_val, expected_mult in declared_roots:
            nullity = trotter.matrix_nullity_shift(G, root_val)
            self.assertEqual(nullity, expected_mult, f"Root {root_val} nullity mismatch")
            total_mult += nullity
        # Total degree theorem: 11 + 2 + 2 + 4 + 2 + 1 + 1 + 1 = 24
        self.assertEqual(total_mult, 24)

    def test_m1_faddeev_leverrier_charpoly(self) -> None:
        """Verify characteristic polynomial of G^{(2)}_{4,1} via Faddeev-LeVerrier."""
        coeffs = trotter.characteristic_polynomial(1, Fraction(1, 10))
        self.assertEqual(len(coeffs), 9)  # degree 8 has 9 coeffs
        self.assertEqual(coeffs[0], Fraction(1))  # leading coefficient

        # Lowest 3 coefficients must be zero due to multiplicity 3 of root 0
        self.assertEqual(coeffs[-1], Fraction(0))
        self.assertEqual(coeffs[-2], Fraction(0))
        self.assertEqual(coeffs[-3], Fraction(0))
        self.assertNotEqual(coeffs[-4], Fraction(0))

        # Check all declared roots evaluate to exact zero
        roots = [
            Fraction(0),
            Fraction(10, 21),
            Fraction(21, 40),
            Fraction(420, 841),
            Fraction(-1, 706440),
        ]
        for r in roots:
            val = trotter.evaluate_polynomial(coeffs, r)
            self.assertEqual(val, Fraction(0), f"Poly eval at {r} is {val}")

    def test_m2_faddeev_leverrier_charpoly(self) -> None:
        """Verify characteristic polynomial of G^{(2)}_{4,2} via Faddeev-LeVerrier."""
        coeffs = trotter.characteristic_polynomial(2, Fraction(1, 10))
        self.assertEqual(len(coeffs), 17)  # degree 16 has 17 coeffs
        self.assertEqual(coeffs[0], Fraction(1))

        # Lowest 7 coefficients must be zero (zero modes = 7)
        for idx in range(1, 8):
            self.assertEqual(coeffs[-idx], Fraction(0))
        self.assertNotEqual(coeffs[-8], Fraction(0))

        # Check negative root evaluates to exact zero
        val = trotter.evaluate_polynomial(coeffs, Fraction(-35281, 90644998440))
        self.assertEqual(val, Fraction(0))

    def test_cyclic_permutation_trace_invariance(self) -> None:
        """Verify cyclic invariance of transfer operator traces."""
        dim, _, _, _, _, P = trotter.get_fock_car_operators()
        r_M = Fraction(1, 10)
        eye = trotter.mat_eye(dim)

        def layer_factor(idx: int) -> list[list[Fraction]]:
            return trotter.mat_add(eye, trotter.mat_scale(P[idx], r_M))

        T0 = trotter.mat_mul(layer_factor(0), layer_factor(2))
        T1 = trotter.mat_mul(layer_factor(1), layer_factor(3))

        tr_01 = trotter.mat_trace(trotter.mat_mul(T0, T1))
        tr_10 = trotter.mat_trace(trotter.mat_mul(T1, T0))
        self.assertEqual(tr_01, tr_10)

    def test_word_reversal_transpose_law(self) -> None:
        """Verify (T0 * T1)^T = T1 * T0 under symmetric layer projectors."""
        dim, _, _, _, _, P = trotter.get_fock_car_operators()
        r_M = Fraction(1, 10)
        eye = trotter.mat_eye(dim)

        def layer_factor(idx: int) -> list[list[Fraction]]:
            return trotter.mat_add(eye, trotter.mat_scale(P[idx], r_M))

        T0 = trotter.mat_mul(layer_factor(0), layer_factor(2))
        T1 = trotter.mat_mul(layer_factor(1), layer_factor(3))

        T_forward = trotter.mat_mul(T0, T1)
        T_reversed = trotter.mat_mul(T1, T0)
        T_forward_T = trotter.mat_transpose(T_forward)

        self.assertEqual(T_forward_T, T_reversed)

    def test_non_cyclic_word_order_trace_split(self) -> None:
        """Exhibit non-cyclic word permutations where traces split (mechanizing DER-49 statement)."""
        dim, _, _, _, _, P = trotter.get_fock_car_operators()
        r_M = Fraction(1, 10)
        eye = trotter.mat_eye(dim)

        def layer_factor(idx: int) -> list[list[Fraction]]:
            return trotter.mat_add(eye, trotter.mat_scale(P[idx], r_M))

        L = [layer_factor(idx) for idx in range(4)]

        # Staggered Trotter word: (L0 * L2) * (L1 * L3)
        word_stag = trotter.mat_mul(trotter.mat_mul(L[0], L[2]), trotter.mat_mul(L[1], L[3]))
        # Sequential Trotter word: (L0 * L1) * (L2 * L3)
        word_seq = trotter.mat_mul(trotter.mat_mul(L[0], L[1]), trotter.mat_mul(L[2], L[3]))

        tr_stag = trotter.mat_trace(word_stag)
        tr_seq = trotter.mat_trace(word_seq)
        # Traces split: 17661/1000 != 706441/40000
        self.assertNotEqual(tr_stag, tr_seq)

    def test_invalid_parameters_raise_value_error(self) -> None:
        """Verify boundary inputs fail closed with ValueError."""
        with self.assertRaises(ValueError):
            trotter.compute_exact_response_matrix(0, Fraction(1, 10))
        with self.assertRaises(ValueError):
            trotter.compute_exact_response_matrix(-1, Fraction(1, 10))
        with self.assertRaises(ValueError):
            trotter.compute_exact_response_matrix(1, Fraction(-1, 1))  # r = -M singular
        with self.assertRaises(ValueError):
            trotter.closed_form_lambda_stag_m1(Fraction(-2, 1))
        with self.assertRaises(ValueError):
            trotter.exact_rational("invalid_fraction")

    def test_forwarding_shim_parity(self) -> None:
        """Verify code/trotter_characteristic_polynomials.py forwarding shim exports identical results."""
        r = Fraction(1, 10)
        res_canon = trotter.compute_exact_response_matrix(1, r)
        res_shim = trotter_shim.compute_exact_response_matrix(1, r)
        self.assertEqual(res_canon["dim_G"], res_shim["dim_G"])
        self.assertEqual(res_canon["zero_modes"], res_shim["zero_modes"])
        self.assertEqual(res_canon["rayleigh_stag"], res_shim["rayleigh_stag"])

        m1_canon = trotter.closed_form_lambda_stag_m1(r)
        m1_shim = trotter_shim.closed_form_lambda_stag_m1(r)
        self.assertEqual(m1_canon, m1_shim)

    def test_claim_hygiene(self) -> None:
        """Verify zero forbidden words appear in source files and this test module."""
        forbidden_tokens = [
            "pro" + "ve",
            "pro" + "ves",
            "pro" + "ved",
            "pro" + "ving",
            "guaran" + "tees",
            "mathemati" + "cally verifies",
            "funda" + "mentally",
            "true intelli" + "gence",
            "impos" + "sible",
            "univer" + "sal",
            "flaw" + "less",
            "perfect" + "ly",
            "clear" + "ly",
            "obvious" + "ly",
            "sim" + "ply",
            "mere" + "ly",
            "weapon" + "ized",
            "meta" + "physics",
            "onto" + "logy",
            "philo" + "sophy",
            "philoso" + "phical",
        ]
        pattern = re.compile(r"\b(?:" + "|".join(re.escape(tok) for tok in forbidden_tokens) + r")\b", re.IGNORECASE)

        for path in [
            ROOT / "scripts" / "trotter_characteristic_polynomials.py",
            ROOT / "code" / "trotter_characteristic_polynomials.py",
            Path(__file__),
        ]:
            text = path.read_text(encoding="utf-8")
            matches = set(pattern.findall(text))
            self.assertFalse(matches, f"Claim Hygiene forbidden term(s) in {path}: {matches}")


if __name__ == "__main__":
    unittest.main()

