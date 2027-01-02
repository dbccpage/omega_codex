"""Models and outcome representations for paper review stages.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from typing import Any, Dict, List


@dataclass
class StageResult:
    stage_index: int
    stage_name: str
    status: str  # PASS, BLOCKED, FAIL, NOT_APPLICABLE, SKIPPED
    details: Dict[str, Any] = field(default_factory=dict)
    errors: List[str] = field(default_factory=list)
    warnings: List[str] = field(default_factory=list)


@dataclass
class SwarmReviewReceipt:
    receipt_schema: str = "omega.swarm_self_review.v1"
    review_id: str = ""
    paper_id: str = "UNKNOWN"
    paper_path: str = ""
    timestamp_utc: str = ""
    authority_effect: str = "None"
    overall_status: str = "PASS"  # PASS, NEEDS_REVISION, BLOCKED
    stages: List[StageResult] = field(default_factory=list)
    summary: Dict[str, Any] = field(default_factory=dict)
    nonclaims: List[str] = field(
        default_factory=lambda: [
            "AuthorityEffect: None",
            "Review findings are proposals; no automated promotion or publication.",
            "Swarm review receipt reflects local deterministic gate execution only.",
        ]
    )
