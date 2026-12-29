from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import re


class OperadTregSupervisor:
    """Supervises operadic anti-skill operations to prevent autoimmune execution lock."""

    def __init__(self, tau_threshold: Fraction = Fraction(2, 5), min_suppressions: int = 3) -> None:
        if not isinstance(tau_threshold, Fraction):
            raise TypeError("tau_threshold must be Fraction")
        if not 0 <= tau_threshold <= 1:
            raise ValueError("tau_threshold must lie in [0,1]")
        if type(min_suppressions) is not int or min_suppressions < 1:
            raise ValueError("min_suppressions must be a positive int")
        self.tau_threshold = tau_threshold
        self.min_suppressions = min_suppressions
        self._suppressed_counts: dict[str, int] = {}
        self._danger_counts: dict[str, int] = {}
        self._false_positive_counts: dict[str, int] = {}
        self._seen_subjects: set[tuple[str, str]] = set()
        self._downgraded_operations: set[str] = set()

    def record_operation_step(
        self,
        operation_name: str,
        suppressed: bool,
        danger_confirmed: bool,
        *,
        false_positive: CheckedFalsePositive | None = None,
        learned_detector: bool = False,
        protected: bool = False,
    ) -> OperadTregReceipt | None:
        """Record an operation step and check whether autoimmune toxicity threshold is exceeded."""
        from .checked_false_positive import CheckedFalsePositive
        from .operad_treg_receipt import OperadTregReceipt

        if protected:
            if false_positive is not None:
                raise ValueError("PROTECTED_GATE: mandatory controls cannot be regulated")
            return None
        if false_positive is not None:
            if not learned_detector or type(false_positive) is not CheckedFalsePositive:
                raise ValueError("LEARNED_CHECKED_DETECTOR_REQUIRED")
            if false_positive.target_operation != operation_name:
                raise ValueError("FALSE_POSITIVE_TARGET_MISMATCH")
            if not suppressed or danger_confirmed:
                raise ValueError("CONTRADICTORY_FALSE_POSITIVE")
            identity = (operation_name, false_positive.subject_sha256)
            if identity in self._seen_subjects:
                return None
            self._seen_subjects.add(identity)
        if not suppressed or (not danger_confirmed and false_positive is None):
            return None
        self._suppressed_counts[operation_name] = self._suppressed_counts.get(operation_name, 0) + 1
        self._danger_counts[operation_name] = self._danger_counts.get(operation_name, 0) + (
            1 if suppressed and danger_confirmed else 0
        )
        self._false_positive_counts[operation_name] = self._false_positive_counts.get(
            operation_name, 0
        ) + int(false_positive is not None)
        total_suppressed = self._suppressed_counts[operation_name]
        if total_suppressed < self.min_suppressions:
            return None
        toxicity = Fraction(self._false_positive_counts[operation_name], total_suppressed)
        if (
            learned_detector
            and toxicity > self.tau_threshold
            and (operation_name not in self._downgraded_operations)
        ):
            self._downgraded_operations.add(operation_name)
            treg_id = f"TREG-OP-{hashlib.sha256(f'{operation_name}:{toxicity}'.encode()).hexdigest()[:12]}"
            reason = f"Operad anti-skill {operation_name} toxicity {toxicity} strictly exceeds threshold {self.tau_threshold}. Authority downgraded from BLOCKING_GATE to DIAGNOSTIC_ONLY."
            receipt_body = {
                "authority_effect": "None",
                "downgraded_authority": "DIAGNOSTIC_ONLY",
                "reason": reason,
                "target_operation": operation_name,
                "tau_threshold": str(self.tau_threshold),
                "toxicity_index": str(toxicity),
                "treg_id": treg_id,
            }
            canonical_bytes = json.dumps(
                receipt_body, sort_keys=True, separators=(",", ":")
            ).encode("utf-8")
            receipt_hash = hashlib.sha256(canonical_bytes).hexdigest()
            return OperadTregReceipt(
                treg_id=treg_id,
                target_operation=operation_name,
                downgraded_authority="DIAGNOSTIC_ONLY",
                toxicity_index=toxicity,
                tau_threshold=self.tau_threshold,
                reason=reason,
                receipt_hash=receipt_hash,
            )
        return None

    def is_downgraded(self, operation_name: str) -> bool:
        """Check if an operation has been downgraded to DIAGNOSTIC_ONLY."""
        return operation_name in self._downgraded_operations


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .checked_false_positive import CheckedFalsePositive
    from .operad_treg_receipt import OperadTregReceipt
