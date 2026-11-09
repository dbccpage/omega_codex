"""Unit tests and negative-control mutations for the One Way of Seeing seam."""
from __future__ import annotations

import importlib.util
from pathlib import Path
import unittest

ROOT = Path(__file__).resolve().parents[1]
_SPEC = importlib.util.spec_from_file_location(
    "check_omega_codex_seam", ROOT / "scripts/check_omega_codex_seam.py"
)
assert _SPEC is not None and _SPEC.loader is not None
ows = importlib.util.module_from_spec(_SPEC)
_SPEC.loader.exec_module(ows)


class TestOneWayOfSeeing(unittest.TestCase):
    def test_counting_account_values(self) -> None:
        res = ows.check_counting_account()
        self.assertEqual(res["correlators"], [1, 1, 1, -1])
        self.assertEqual(res["chsh"], 4)
        self.assertEqual(res["basis_defect"], 4)
        self.assertEqual(res["unit_comparison_totals"], [2, 4])
        self.assertEqual(res["diag_comparison_totals"], [4, 4])

    def test_independence_one_way(self) -> None:
        res = ows.check_independence(limit=20)
        self.assertEqual(res["grid_limit"], 20)

    def test_certificates(self) -> None:
        res = ows.check_independence(limit=5)
        self.assertEqual(res["e1_certificates"], [(1, -1), (1, 0), (1, 1)])
        self.assertEqual(res["fminus_certificates"], [(1, -1)])

    def test_bit_clause_tables(self) -> None:
        res = ows.check_bit_clause()
        self.assertEqual(res["pr_bit_lhs"], 8)
        self.assertEqual(res["all_agree_bit_lhs"], 4)

    def test_signed_permutations_exactly_eight(self) -> None:
        res = ows.check_signed_permutations(limit=2)
        self.assertEqual(res["survivor_count"], 8)

    def test_quartic_not_conserved_quadratic_conserved(self) -> None:
        res = ows.check_pair_scalars()
        self.assertEqual(res["quartic_before_num"], 1348)
        self.assertEqual(res["quartic_after_num"], 2402)
        self.assertEqual(res["denom"], 2500)

    def test_conjugate_state(self) -> None:
        c1 = (-3, -8)
        c2 = (12, -2)
        self.assertEqual(ows.rt2_add(ows.g_quad(c1), ows.g_quad(c2)), (289, 0))
        self.assertEqual(ows.rt2_add(ows.g_conj(c1), ows.g_conj(c2)), (289, 0))
        self.assertNotEqual(
            ows.rt2_mul(ows.g_mid2((1, 1)), ows.g_mid2((1, 1))),
            ows.rt2_double(ows.g_mid2((3, 2))),
        )

    def test_conservation_grid(self) -> None:
        res = ows.check_conservation_grid()
        self.assertEqual(res["grid_pairs_checked"], 625)

    def test_polarization_and_gram(self) -> None:
        res = ows.check_polarization()
        self.assertTrue(res["polarization_checked"])

    def test_boundaries(self) -> None:
        res = ows.check_boundaries()
        self.assertEqual(res["indefinite_capacity_values"], [1, 1, 6, -2])

    def test_rt2_pos_strict_at_zero(self) -> None:
        self.assertFalse(ows.rt2_pos((0, 0)))
        self.assertTrue(ows.rt2_pos((1, 0)))
        self.assertTrue(ows.rt2_pos((0, 1)))
        self.assertTrue(ows.rt2_pos((-1, 1)))
        self.assertFalse(ows.rt2_pos((1, -1)))

    def test_q1_vs_h1_and_weight_separation_recurrence(self) -> None:
        res = ows.check_glossary_recurrence_controls()
        self.assertEqual(res["active_triangle_closure"], 1)
        self.assertFalse(res["active_triangle_in_h1"])
        self.assertEqual(res["zero_weight_active_residual"], 0)
        self.assertEqual(res["positive_weight_active_residual"], 1)

    def test_gauge_normalization_not_cost_preserving_and_readout_nonnegative(self) -> None:
        res = ows.check_glossary_recurrence_controls()
        self.assertEqual(res["gauge_shifted_costs"], [0, 2])
        self.assertEqual(res["signed_readout_weights"], [[1, 2], [1, 2]])
        self.assertEqual(ows.counting_readout_weights((0, 0)), ((0, 0), (0, 0)))

    def test_review_recurrence_controls(self) -> None:
        res = ows.check_review_recurrence_controls()
        self.assertEqual(res["gconj_multiplicative_pairs"], 625)
        self.assertEqual(res["rational_chsh"], {"d": 10, "bit_numerator": 392, "s_numerator": 28})
        # Mutation: a nonlinear map passes reversibility, negation, and cost checks yet is
        # not additive, so the signed-permutation classification must require additivity.
        u = (1, 0)
        self.assertNotEqual(ows.nl_swap((u[0] + u[0], u[1] + u[1])),
                            tuple(2 * x for x in ows.nl_swap(u)))

    def test_mutations_rejected(self) -> None:
        # 1. Table entry changed (e = 2) fails nonnegativity at (a=1, b=-1)
        self.assertLess(ows.prob4(2, 1, -1), 0)
        # 2. Probe (2, 0) fails bound and reads e1 above its cost
        bad_probe = (2, 0)
        self.assertGreater(ows.iabs(bad_probe[0]), 1)
        self.assertGreater(ows.pairing(bad_probe, (1, 0)), ows.count_cost((1, 0)))
        # 3. Quartic readout fails conservation at (3, 4)
        q_plus = ows.g_quad(ows.g_quad(ows.cmp_plus((3, 0), (4, 0))))
        q_minus = ows.g_quad(ows.g_quad(ows.cmp_minus((3, 0), (4, 0))))
        self.assertNotEqual(
            ows.rt2_add(q_plus, q_minus),
            ows.rt2_double(
                ows.rt2_double(
                    ows.rt2_add(
                        ows.g_quad(ows.g_quad((3, 0))),
                        ows.g_quad(ows.g_quad((4, 0))),
                    )
                )
            ),
        )
        # 4. Mixing map T(e1) = (1, 1) fails cost preservation
        self.assertNotEqual(ows.count_cost((1, 1)), ows.count_cost((1, 0)))
        # 5. Conservation check with rt2_double applied once instead of twice fails
        x, y = (1, 0), (0, 1)
        lhs = ows.rt2_add(ows.g_quad(ows.cmp_plus(x, y)), ows.g_quad(ows.cmp_minus(x, y)))
        wrong_rhs = ows.rt2_double(ows.rt2_add(ows.g_quad(x), ows.g_quad(y)))
        self.assertNotEqual(lhs, wrong_rhs)


if __name__ == "__main__":
    unittest.main()
