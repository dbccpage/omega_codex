"""Property and exact arithmetic tests for {{PAPER_TITLE}}."""

from __future__ import annotations

import sys
from fractions import Fraction
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from _template_core import example_cyclic_complex


def test_obstruction_evaluation() -> None:
    complex_ = example_cyclic_complex()
    v_vals = [Fraction(0), Fraction(1), Fraction(2)]
    d0_v = complex_.coboundary_0(v_vals)
    assert d0_v == [Fraction(1), Fraction(1), Fraction(-2)]
    # Sum around cycle of gradient must be zero
    assert sum(d0_v) == Fraction(0)


def test_cyclic_symmetry() -> None:
    complex_ = example_cyclic_complex()
    mass = complex_.evaluate_phi1([Fraction(1), Fraction(1), Fraction(1)])
    assert mass == Fraction(3)
