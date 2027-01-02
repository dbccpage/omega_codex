"""Transitional delegator for cochain domain models.

AuthorityEffect: None.

Canonical domain module: ``omega_engine_pfp.domain.bounded_contexts.mathematics.cochain``
"""

from __future__ import annotations

from omega_engine_pfp.domain.bounded_contexts.mathematics.cochain import (
    ClosedNonExactClass,
    CochainRefusal,
    ExactCoboundary,
    NonClosedEdgeData,
    PrimeTriadContext,
    PromptCellComplex,
    _fraction_to_wire,
    _parse_bigint,
    _parse_fraction,
    evaluate_prompt_cochain,
)

__all__ = [
    "ClosedNonExactClass",
    "CochainRefusal",
    "ExactCoboundary",
    "NonClosedEdgeData",
    "PrimeTriadContext",
    "PromptCellComplex",
    "_fraction_to_wire",
    "_parse_bigint",
    "_parse_fraction",
    "evaluate_prompt_cochain",
]
