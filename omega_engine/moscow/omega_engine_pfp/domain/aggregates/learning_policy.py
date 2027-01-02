"""Compatibility re-exports for routing policy types.

Canonical domain types live in `omega_engine_pfp.domain.routing`.
AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_pfp.domain.routing import (
    TERMINALIZER_ID,
    FrozenCorpus,
    LearningPolicyV1,
    PolicyScore,
    PolicySearchSolver,
    RoutingHypothesis,
    RoutingPolicyProjector,
    SelfImprovementReceipt,
    evaluate_policy,
    paired_promotion_rescore,
    propose_routing_update,
)

_paired_promotion_rescore = paired_promotion_rescore

__all__ = [
    "FrozenCorpus",
    "LearningPolicyV1",
    "PolicyScore",
    "PolicySearchSolver",
    "RoutingHypothesis",
    "RoutingPolicyProjector",
    "SelfImprovementReceipt",
    "TERMINALIZER_ID",
    "_paired_promotion_rescore",
    "evaluate_policy",
    "paired_promotion_rescore",
    "propose_routing_update",
]
