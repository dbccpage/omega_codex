"""Prompt Gate Evaluation Receipt Value Object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True)
class PromptGateReceipt:
    """Preflight outcome, not mathematical certification or execution authority."""

    prompt_uri: str
    status: str  # "PASS" or "REFUSED"
    anti_ops_evaluated: tuple[str, ...] = ()
    anti_ops_fired: tuple[str, ...] = ()
    antibodies_evaluated: tuple[str, ...] = ()
    antibodies_fired: tuple[str, ...] = ()
    operad_operation_id: str | None = None
    residual_degrees_of_freedom: int = 0
    refusal_code: str | None = None
    refusal_message: str | None = None
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        """PH-RECEIPT-01: success and refusal evidence cannot contradict."""
        if self.status not in {"PASS", "REFUSED"} or self.authority_effect != "None":
            raise ValueError("Invalid prompt gate receipt status or authority")
        if type(self.residual_degrees_of_freedom) is not int or self.residual_degrees_of_freedom < 0:
            raise ValueError("Residual declared-check count must be a nonnegative integer")
        if self.status == "PASS" and (
            self.residual_degrees_of_freedom or self.refusal_code is not None
            or self.refusal_message is not None or self.anti_ops_fired or self.antibodies_fired
        ):
            raise ValueError("PASS cannot retain refused or outstanding checks")
        if self.status == "REFUSED" and (
            type(self.refusal_code) is not str or not self.refusal_code.strip()
            or type(self.refusal_message) is not str or not self.refusal_message.strip()
        ):
            raise ValueError("REFUSED requires a code and message")

    @property
    def passed(self) -> bool:
        return self.status == "PASS"

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": "omega.prompt_hierarchy.gate_receipt.v1",
            "prompt_uri": self.prompt_uri,
            "status": self.status,
            "anti_ops_evaluated": list(self.anti_ops_evaluated),
            "anti_ops_fired": list(self.anti_ops_fired),
            "antibodies_evaluated": list(self.antibodies_evaluated),
            "antibodies_fired": list(self.antibodies_fired),
            "operad_operation_id": self.operad_operation_id,
            "residual_degrees_of_freedom": self.residual_degrees_of_freedom,
            "refusal_code": self.refusal_code,
            "refusal_message": self.refusal_message,
            "authority_effect": self.authority_effect,
        }


__all__ = ["PromptGateReceipt"]
