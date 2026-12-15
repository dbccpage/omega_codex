"""Domain aggregate root for bounded evidence packets."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Any

from .identifiers import TOKEN_ESTIMATE_METHOD


class BudgetStatus(str, Enum):
    COMPLETE_WITHIN_BUDGET = "COMPLETE_WITHIN_BUDGET"
    PARTIAL_BUDGET_TRUNCATED = "PARTIAL_BUDGET_TRUNCATED"
    INSUFFICIENT_CONTEXT_BUDGET = "INSUFFICIENT_CONTEXT_BUDGET"


@dataclass(frozen=True)
class EvidencePacket:
    """Bounded, source-pinned evidence packet enforcing atomic applicability bundles."""

    question: str
    snapshot_revision: str
    token_budget: int
    estimated_tokens_used: int
    budget_status: BudgetStatus
    included_result_cards: tuple[dict[str, Any], ...]
    included_term_definitions: dict[str, Any]
    included_dependencies: tuple[dict[str, Any], ...]
    included_passages: tuple[dict[str, Any], ...]
    missing_evidence_warnings: tuple[str, ...]
    omitted_count: int
    omitted_by_budget: tuple[dict[str, Any], ...]
    minimum_required_tokens_for_first_bundle: int | None = None
    token_estimate_method: str = TOKEN_ESTIMATE_METHOD
    omission_manifest_handle: str | None = None
    omission_manifest: tuple[dict[str, Any], ...] = ()

    def to_dict(self) -> dict[str, Any]:
        payload: dict[str, Any] = {
            "question": self.question,
            "snapshot_revision": self.snapshot_revision,
            "token_budget": self.token_budget,
            "token_estimate_method": self.token_estimate_method,
            "estimated_tokens_used": self.estimated_tokens_used,
            "budget_status": self.budget_status.value,
            "included_result_cards": list(self.included_result_cards),
            "included_term_definitions": dict(self.included_term_definitions),
            "included_dependencies": list(self.included_dependencies),
            "included_passages": list(self.included_passages),
            "missing_evidence_warnings": list(self.missing_evidence_warnings),
            "omitted_count": self.omitted_count,
            "omitted_by_budget": list(self.omitted_by_budget),
        }
        if self.minimum_required_tokens_for_first_bundle is not None:
            payload["minimum_required_tokens_for_first_bundle"] = self.minimum_required_tokens_for_first_bundle
        if self.omission_manifest_handle is not None:
            payload["omission_manifest_handle"] = self.omission_manifest_handle
        return payload
