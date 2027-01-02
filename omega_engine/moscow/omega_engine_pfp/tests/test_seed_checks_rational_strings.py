"""rational() accepts only integers and p/q strings in ASCII digits.

AuthorityEffect: None.
"""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_pfp.infrastructure.pilot_runners.seed_checks import SeedCheckFailure, rational


@pytest.mark.parametrize(
    "text", ["0.5", "1e3", "1E3", " 1/2 ", " 1/2", "1/2 ", "1 /2", ".5", "5.", "1_0", "1/0", "1/-2x", "٣", "1/٣", "", "nan", "inf", "1.0/2"]
)
def test_decimal_exponent_padded_and_non_ascii_strings_refuse(text) -> None:
    with pytest.raises(SeedCheckFailure, match="^NON_EXACT_RATIONAL$"):
        rational(text)


@pytest.mark.parametrize("value", [0.5, True, False, None, [1], Fraction(1, 2)])
def test_non_int_non_str_values_refuse(value) -> None:
    with pytest.raises(SeedCheckFailure, match="^NON_EXACT_RATIONAL$"):
        rational(value)


@pytest.mark.parametrize(
    ("value", "expected"),
    [("1/2", Fraction(1, 2)), (3, Fraction(3)), ("3", Fraction(3)), ("-3/6", Fraction(-1, 2)), ("+7", Fraction(7)), ("0", Fraction(0))],
)
def test_exact_integers_and_ratios_pass(value, expected) -> None:
    assert rational(value) == expected
