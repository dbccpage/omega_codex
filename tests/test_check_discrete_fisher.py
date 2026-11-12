"""Tests for scripts/check_discrete_fisher.py. FINITE_COMPUTATION at the stated bounds."""
from __future__ import annotations

import importlib.util
import unittest
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "scripts/check_discrete_fisher.py"
spec = importlib.util.spec_from_file_location("check_discrete_fisher", SCRIPT)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)

RES = m.run()


def forward_slope_closed_form(rho, j):
    """Independent rule: the partial derivative of the forward form written out by hand."""
    n = len(rho)
    left, here, right = rho[(j - 1) % n], rho[j], rho[(j + 1) % n]
    return (2 * (here - left) / left - 2 * (right - here) / here
            - (right - here) ** 2 / here ** 2)


def mean_slope_closed_form(rho, j):
    """Independent rule: the partial derivative of the mean form written out by hand."""
    n = len(rho)
    left, here, right = rho[(j - 1) % n], rho[j], rho[(j + 1) % n]
    return (2 * (here - left) * (3 * left + here) / (left + here) ** 2
            - 2 * (right - here) * (here + 3 * right) / (here + right) ** 2)


def difference_quotient_limit(form, rho, j):
    """Independent rule: for a rational function, f(x + h) - f(x - h) over 2h at two step
    sizes h and h/2, extrapolated; exact in the limit only, so used as a bound check."""
    out = []
    for h in (Fraction(1, 10 ** 6), Fraction(1, 2 * 10 ** 6)):
        up, down = list(rho), list(rho)
        up[j] += h
        down[j] -= h
        out.append((form(up) - form(down)) / (2 * h))
    return (4 * out[1] - out[0]) / 3


class T(unittest.TestCase):
    def test_verdict(self):
        self.assertEqual(RES["verdict"], "PASS")

    def test_counts(self):
        self.assertEqual(RES["rings"], 3 ** 3 + 3 ** 4 + 3 ** 5 + 3 ** 6)
        self.assertEqual(RES["constant_rings"], 12)
        self.assertEqual(RES["flat_rings"], 12)
        self.assertEqual(RES["ring_step_cases"],
                         sum(3 ** n * n for n in (3, 4, 5, 6)) * len(m.MOVES))
        self.assertEqual(RES["ring_step_failures"], 0)
        self.assertEqual(sum(RES["forward_remainder_sign_counts"].values()), RES["rings"])
        self.assertEqual(RES["forward_remainder_sign_counts"]["zero"], 12)

    def test_negative_cases_refused(self):
        self.assertEqual(set(RES["negative_cases"].values()), {"REFUSED"})

    def test_jet_slopes_against_closed_forms(self):
        for table in [(1, 2, 3), (3, 1, 2, 2), (2, 5, 1, 7, 3), (1, 1, 1, 1)]:
            rho = [Fraction(x * x) for x in table]
            for j in range(len(rho)):
                self.assertEqual(m.slope_in_rho(m.form_forward, rho, j),
                                 forward_slope_closed_form(rho, j), (table, j))
                self.assertEqual(m.slope_in_rho(m.form_mean, rho, j),
                                 mean_slope_closed_form(rho, j), (table, j))

    def test_jet_slopes_against_difference_quotients(self):
        rho = [Fraction(x * x) for x in (2, 5, 1, 7, 3)]
        for form in (m.form_forward, m.form_mean):
            for j in range(len(rho)):
                exact = m.slope_in_rho(form, rho, j)
                near = difference_quotient_limit(form, rho, j)
                self.assertLess(abs(exact - near), Fraction(1, 10 ** 12), (form.__name__, j))

    def test_amplitude_slope_is_minus_four_lap_over_a(self):
        a = [Fraction(x) for x in (2, 5, 1, 7, 3)]
        for j in range(len(a)):
            self.assertEqual(m.slope_of_energy_in_rho(a, j), -4 * m.lap(a, j) / a[j])

    def test_ring_step_on_rational_table(self):
        a = [Fraction(1, 2), Fraction(7, 3), Fraction(5), Fraction(2, 9)]
        e = Fraction(-4, 7)
        for j in range(4):
            moved = list(a)
            moved[j] += e
            self.assertEqual(m.energy(moved) - m.energy(a), -2 * e * m.lap(a, j) + 2 * e * e)

    def test_broken_inputs_are_noticed(self):
        """A wrong remainder formula and a wrong step formula must be told from the right ones."""
        a = [Fraction(1), Fraction(2), Fraction(4)]
        rho = [x * x for x in a]
        pairs = [(a[k], a[(k + 1) % 3]) for k in range(3)]
        wrong = sum((y - x) ** 3 * (y + 2 * x) / (x * x) for x, y in pairs)
        self.assertNotEqual(m.form_forward(rho) - 4 * m.energy(a), wrong)
        moved = [a[0], a[1] + 1, a[2]]
        self.assertNotEqual(m.energy(moved) - m.energy(a), -2 * m.lap(a, 1) + 1)
        self.assertNotEqual(m.form_forward(rho), 4 * m.energy(a))


if __name__ == "__main__":
    unittest.main()
