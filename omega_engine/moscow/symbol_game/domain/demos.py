"""Transitional delegator for demos domain contracts.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.demos``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.demos import (
    CheckerPort,
    DemoRefusal,
    ProposalPort,
    Scenario,
    exact_functional,
    refuse_model_functionals,
    strict_descent,
)

__all__ = [
    "CheckerPort",
    "DemoRefusal",
    "ProposalPort",
    "Scenario",
    "exact_functional",
    "refuse_model_functionals",
    "strict_descent",
]
