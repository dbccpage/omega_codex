"""Transitional delegator for ProposalEvaluator domain service.

AuthorityEffect: None.

Canonical domain service: ``omega_engine_pfp.domain.services.evaluator``
"""

from __future__ import annotations

from omega_engine_pfp.domain.services.evaluator import (
    EvaluatorConfig,
    KillReason,
    ProposalEvaluationResult,
    ProposalEvaluator,
)

__all__ = [
    "EvaluatorConfig",
    "KillReason",
    "ProposalEvaluationResult",
    "ProposalEvaluator",
]
