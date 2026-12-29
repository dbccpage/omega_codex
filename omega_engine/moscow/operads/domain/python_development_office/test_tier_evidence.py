from __future__ import annotations

from dataclasses import dataclass
from enum import Enum


@dataclass(frozen=True)
class TestTierEvidence:
    """Execution evidence for one test tier, never a coverage claim."""

    tier: str
    matched_files: tuple[str, ...]
    status: str
    receipt_id: str | None = None
    test_count: int | None = None
    completed_at: str | None = None
    mutation_score: float | None = None
    detail: str = ""

    def __post_init__(self) -> None:
        statuses = {
            "MISSING_TEST_FILES",
            "MISSING_RECEIPT",
            "VERIFIED_EXECUTION",
            "MUTATION_STYLE_VERIFIED",
            "MUTATION_ENGINE_VERIFIED",
            "INVALID_RECEIPT",
        }
        if self.status not in statuses:
            raise ValueError(f"unsupported test tier status: {self.status!r}")
