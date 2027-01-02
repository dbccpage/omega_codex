"""Generalized bounded critic-target loops (EPIC-OE-WOLAND-005 Feature A4).

Coordinates paired iterative cycles (e.g., Begemot-Koroviev builder-critic,
Koroviev-Bezdomny reviewer-learner) that repeat until the critic reports
zero findings or a declared round limit is reached.

AuthorityEffect: None.
"""

from __future__ import annotations

from collections.abc import Callable
from typing import Any


class BoundedCriticTargetLoop:
    """Generalized bounded critic-target loop abstraction.

    Executes repeated rounds of (critic evaluate -> target repair) until:
    1. Critic reports 0 new findings (clean pass), OR
    2. Loop hits declared max_rounds (returns ROUND_LIMIT_REACHED).
    Tracks before/after defect reduction for yardstick measurement.
    """

    def __init__(self, critic_role: str, target_role: str, max_rounds: int = 10) -> None:
        if type(max_rounds) is not int or max_rounds <= 0:
            raise ValueError("MAX_ROUNDS_MUST_BE_POSITIVE")
        if not critic_role or not isinstance(critic_role, str):
            raise ValueError("CRITIC_ROLE_REQUIRED")
        if not target_role or not isinstance(target_role, str):
            raise ValueError("TARGET_ROLE_REQUIRED")
        self.critic_role = critic_role
        self.target_role = target_role
        self.max_rounds = max_rounds

    def run(
        self,
        initial_artifact: str,
        critic_fn: Callable[[str], list[str]],
        target_fn: Callable[[str, list[str]], str],
    ) -> dict[str, Any]:
        """Execute the bounded loop on an initial artifact."""
        artifact = initial_artifact
        rounds_history: list[dict[str, Any]] = []
        initial_findings = list(critic_fn(artifact))
        initial_defect_count = len(initial_findings)

        if initial_defect_count == 0:
            return {
                "status": "IMMEDIATE_CLEAN_PASS",
                "rounds_executed": 0,
                "initial_defects": 0,
                "final_defects": 0,
                "defect_reduction": 0,
                "artifact": artifact,
                "history": [],
            }

        current_findings = initial_findings
        round_idx = 0

        while round_idx < self.max_rounds and len(current_findings) > 0:
            round_idx += 1
            repaired_artifact = target_fn(artifact, current_findings)
            next_findings = list(critic_fn(repaired_artifact))

            rounds_history.append({
                "round": round_idx,
                "critic": self.critic_role,
                "target": self.target_role,
                "findings_before": current_findings,
                "findings_after": next_findings,
                "defects_resolved": len(current_findings) - len(next_findings),
            })

            artifact = repaired_artifact
            current_findings = next_findings

        final_defect_count = len(current_findings)
        status = "CLEAN_PASS" if final_defect_count == 0 else "ROUND_LIMIT_REACHED"

        return {
            "status": status,
            "rounds_executed": round_idx,
            "initial_defects": initial_defect_count,
            "final_defects": final_defect_count,
            "defect_reduction": initial_defect_count - final_defect_count,
            "artifact": artifact,
            "history": rounds_history,
        }
