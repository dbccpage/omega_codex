"""Unary residual-carrier interpretation of OEOP planar terms."""

from __future__ import annotations

from typing import Any

from omega_engine.moscow.operads.domain.operad.residual_multicategory import MulticategoryTerm
from omega_engine_woland.domain.residual_algebra.residual_sorts import (
    EMPTY_RESIDUAL,
    Residual,
    Residual1Cochain,
)


def evaluate_residual_term(
    term: MulticategoryTerm, carrier: Any
) -> tuple[Any, Residual, list[Residual1Cochain]]:
    """Evaluate unary residual packages; multi-input interpretation is unsupported."""
    if len(term.inputs) != 1 or term.slots is None or len(term.slots) != 1:
        raise ValueError("Residual evaluation requires unary terms")
    current_carrier = carrier
    absorbed_residual = EMPTY_RESIDUAL
    cochains: list[Residual1Cochain] = []
    for child in term.children:
        current_carrier, child_residual, child_cochains = evaluate_residual_term(
            child, current_carrier
        )
        absorbed_residual = absorbed_residual.absorb(child_residual)
        cochains.extend(child_cochains)
    post = term.op.apply_transform(current_carrier)
    cochain = term.op.extract_residual(current_carrier, post)
    cochains.append(cochain)
    absorbed_residual = absorbed_residual.absorb(
        Residual(obligations=cochain.defects, risk=cochain.mass)
    )
    return post, absorbed_residual, cochains
