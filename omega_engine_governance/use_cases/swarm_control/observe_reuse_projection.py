"""Derived read-only observation and reuse projection (Pass 6 / Stage E).

AuthorityEffect: None.
Derives recurring refusal reasons, conflict classes, and timing statistics from
the immutable event tape without self-modifying code, leases, policies, or decisions.
"""

from __future__ import annotations

import hashlib
from dataclasses import dataclass
from typing import Any

from ...domain.swarm_control import EventTape


class ProjectionModificationForbidden(PermissionError):
    """Refusal for self-modification attempts inside observation projection."""

    def __init__(self, code: str) -> None:
        super().__init__(f"PROJECTION_MODIFICATION_FORBIDDEN: {code}")


@dataclass(frozen=True, slots=True)
class ReuseRecommendation:
    """Read-only recommendation derived from event history."""

    recommendation_id: str
    target_class: str
    observed_frequency: int
    recommendation_summary: str
    evidence_event_ids: tuple[str, ...]


class ObserveReuseProjection:
    """Pure analytical projection over immutable event tape ranges."""

    def analyze_event_range(
        self,
        tape: EventTape,
        start_seq: int = 0,
        end_seq: int | None = None,
    ) -> dict[str, Any]:
        """Compute read-only statistical summary over a specified slice of events."""
        entries = tape.entries[
            start_seq : (end_seq if end_seq is not None else len(tape.entries))
        ]

        transition_counts: dict[str, int] = {}
        for entry in entries:
            t = entry.transition_type
            transition_counts[t] = transition_counts.get(t, 0) + 1

        recommendations: list[ReuseRecommendation] = []
        # Derive pattern recommendations if recurring events detected
        if transition_counts.get("WORKER_KILLED", 0) > 0:
            evidence_ids = tuple(
                e.event_id for e in entries if e.transition_type == "WORKER_KILLED"
            )
            rec_id = hashlib.sha256(
                f"rec_kill_{len(evidence_ids)}".encode()
            ).hexdigest()
            recommendations.append(
                ReuseRecommendation(
                    recommendation_id=rec_id,
                    target_class="WORKER_LIFECYCLE",
                    observed_frequency=transition_counts["WORKER_KILLED"],
                    recommendation_summary="Audit worker resource allocation and timeouts to mitigate sticky kills",
                    evidence_event_ids=evidence_ids,
                )
            )

        return {
            "start_seq": start_seq,
            "end_seq": start_seq + len(entries),
            "total_events_analyzed": len(entries),
            "transition_distribution": transition_counts,
            "recommendations": [
                {
                    "id": r.recommendation_id,
                    "target_class": r.target_class,
                    "frequency": r.observed_frequency,
                    "summary": r.recommendation_summary,
                    "evidence_event_ids": list(r.evidence_event_ids),
                }
                for r in recommendations
            ],
            "authority_effect": "None",
        }

    def promote_to_policy(self, *args: Any, **kwargs: Any) -> None:
        """Explicitly forbidden: observation projection cannot self-promote."""
        raise ProjectionModificationForbidden(
            "OBSERVE_PROJECTION_CANNOT_PROMOTE_TO_POLICY"
        )
