"""Self-improvement outcome receipt for policy routing.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import TYPE_CHECKING, Any

from .score import PolicyScore

if TYPE_CHECKING:
    from omega_engine_pfp.domain.entities.lab import RunReceipt


@dataclass(frozen=True, slots=True)
class SelfImprovementReceipt:
    """Outcome record of an evaluated and optionally applied routing policy update."""

    baseline_policy: tuple[str, ...]
    proposed_policy: tuple[str, ...]
    training_baseline: PolicyScore
    training_proposed: PolicyScore
    held_out_baseline: PolicyScore
    held_out_proposed: PolicyScore
    policy_packet_run: RunReceipt | Any
    non_regression_passed: bool
    strict_improvement: bool
    promotion_isolation_attested: bool
    promotion_rescore_passed: bool
    applied_locally: bool
    authority_effect: str = field(default="None")
