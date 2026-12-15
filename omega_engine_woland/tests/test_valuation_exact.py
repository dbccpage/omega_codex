"""Exact valuation receipts. AuthorityEffect: None."""

from __future__ import annotations

from fractions import Fraction

import pytest

from omega_engine_woland.domain.domain_laws import WolandDomainError
from omega_engine_woland.domain.residual_algebra.licensing_boundary import ValuationReceipt
from omega_engine_woland.domain.residual_algebra.residual_sorts import R_RED, Residual1Cochain
from omega_engine_woland.use_cases.software_dev_bout_use_case import DefaultObstructionValuator


@pytest.mark.parametrize("field", ["phi_1", "gamma_2", "phi_ret", "phi_claim"])
def test_a_float_component_is_refused(field: str) -> None:
    values = {"phi_1": Fraction(0), "gamma_2": Fraction(0), "phi_ret": Fraction(0), "phi_claim": Fraction(0)}
    values[field] = 0.1
    with pytest.raises(WolandDomainError) as caught:
        ValuationReceipt(R_RED, **values)
    assert caught.value.code == "WOLAND_VALUATION_NOT_EXACT"


def test_the_defaults_are_exact_zero() -> None:
    receipt = ValuationReceipt(R_RED, Fraction(1, 3))
    assert (receipt.gamma_2, receipt.phi_ret, receipt.phi_claim) == (Fraction(0), Fraction(0), Fraction(0))
    assert all(type(v) is Fraction for v in (receipt.gamma_2, receipt.phi_ret, receipt.phi_claim))


def test_the_valuator_keeps_the_cochain_mass_exact() -> None:
    cochains = (Residual1Cochain(R_RED, Fraction(1, 3)), Residual1Cochain(R_RED, Fraction(1, 6)))
    receipt = DefaultObstructionValuator().value_cochains(cochains)
    assert (receipt.phi_1, receipt.gamma_2) == (Fraction(1, 3), Fraction(1, 2))
    assert type(receipt.phi_1) is Fraction and type(receipt.gamma_2) is Fraction


def test_an_empty_cochain_list_is_exact_zero() -> None:
    receipt = DefaultObstructionValuator().value_cochains(())
    assert (receipt.phi_1, receipt.gamma_2) == (Fraction(0), Fraction(0))
