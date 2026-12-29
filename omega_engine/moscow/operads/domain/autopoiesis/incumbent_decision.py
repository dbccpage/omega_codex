"""IncumbentDecisionV1 and ConfirmationIndependencePolicy domain models.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass

from .evaluation_receipt_v1 import EvaluationReceiptV1
from .incumbent_decision_v1 import IncumbentDecisionV1


@dataclass(frozen=True)
class ConfirmationIndependencePolicy:
    """Evaluates whether confirmation receipts demonstrate independent verification from selection receipts."""

    @staticmethod
    def verify_independence(
        selection_receipts: tuple[EvaluationReceiptV1, ...],
        confirmation_receipts: tuple[EvaluationReceiptV1, ...],
        *,
        proposed_candidate: str,
        experiment: str | None = None,
    ) -> bool:
        if not selection_receipts or not confirmation_receipts:
            raise ValueError("EMPTY_RECEIPTS")

        selection_ids = {r.receipt_id for r in selection_receipts}
        confirmation_ids = {r.receipt_id for r in confirmation_receipts}
        if selection_ids & confirmation_ids:
            raise ValueError("OVERLAPPING_RECEIPT_IDENTITIES")

        for r in selection_receipts + confirmation_receipts:
            if r.candidate != proposed_candidate:
                raise ValueError("RECEIPT_CANDIDATE_MISMATCH")
            if experiment is not None and r.experiment != experiment:
                raise ValueError("RECEIPT_EXPERIMENT_MISMATCH")
            if not r.private_pass or r.status not in ("HOST_ACCEPTED", "FIXTURE_VERIFIED"):
                raise ValueError("RECEIPT_NOT_PASSED")

        selection_occurrences = {r.occurrence for r in selection_receipts}
        confirmation_occurrences = {r.occurrence for r in confirmation_receipts}
        if selection_occurrences & confirmation_occurrences:
            raise ValueError("NON_INDEPENDENT_OCCURRENCE")

        return True


__all__ = ["IncumbentDecisionV1", "ConfirmationIndependencePolicy"]
