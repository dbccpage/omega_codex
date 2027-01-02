"""Thin operator status and control projection (Pass 6 / Stage D / P3-11).

AuthorityEffect: None.
Renders read-only views over active campaigns, packets, leases, and events;
dispatches sticky kills through library controls; strictly prohibited from self-issuing decisions,
bypassing fences, or claiming production authority when test-only trust roots apply.
"""

from __future__ import annotations

from typing import Any
from .n10_pilot import N10PilotCampaign


class OperatorAuthorityViolation(PermissionError):
    """Refusal for operator surface authority bypass attempts."""

    def __init__(self, code: str) -> None:
        super().__init__(f"OPERATOR_AUTHORITY_VIOLATION: {code}")


class OperatorProjection:
    """Read-only presentation and controlled library dispatch surface."""

    def __init__(self, *, is_test_only_trust_root: bool = True) -> None:
        self.is_test_only_trust_root = is_test_only_trust_root

    def render_campaign_view(self, campaign: N10PilotCampaign) -> dict[str, Any]:
        """Project current campaign and worker state."""
        metrics = campaign.get_campaign_metrics()
        decision_ceiling = (
            "TEST_ONLY_EXTERNAL_DECISION" if self.is_test_only_trust_root else "PRODUCTION_AUTHENTICATED_HUMAN"
        )
        return {
            "campaign_id": campaign.campaign_id,
            "decision_ceiling": decision_ceiling,
            "production_apply_authorized": not self.is_test_only_trust_root,
            "capacity": campaign.max_workers,
            "merge_in_flight": metrics["merge_in_flight"],
            "illegal_land_count": metrics["illegal_land_count"],
            "active_worker_count": metrics["active_worker_count"],
            "killed_worker_count": metrics["killed_worker_count"],
            "total_tape_entries": metrics["total_tape_entries"],
            "authority_effect": "None",
        }

    def request_worker_kill(
        self,
        campaign: N10PilotCampaign,
        worker_id: str,
        lease_id: str | None = None,
    ) -> dict[str, Any]:
        """Dispatch sticky kill via the canonical library control."""
        campaign.kill_worker(worker_id, lease_id)
        return {
            "status": "DISPATCHED",
            "action": "STICKY_KILL",
            "worker_id": worker_id,
            "lease_id": lease_id,
        }

    def self_issue_decision(self, *args: Any, **kwargs: Any) -> None:
        """Explicitly forbidden: operator cannot mint decisions."""
        raise OperatorAuthorityViolation("OPERATOR_CANNOT_ISSUE_DECISIONS")

    def bypass_lease_fence(self, *args: Any, **kwargs: Any) -> None:
        """Explicitly forbidden: operator cannot bypass fences."""
        raise OperatorAuthorityViolation("OPERATOR_CANNOT_BYPASS_FENCE")
