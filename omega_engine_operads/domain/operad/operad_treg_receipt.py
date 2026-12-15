from __future__ import annotations
from dataclasses import dataclass
from fractions import Fraction
import hashlib
import json
import re


@dataclass(frozen=True, slots=True)
class OperadTregReceipt:
    """Receipt emitted when an operadic anti-skill is downgraded."""

    treg_id: str
    target_operation: str
    downgraded_authority: str
    toxicity_index: Fraction
    tau_threshold: Fraction
    reason: str
    receipt_hash: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if not isinstance(self.treg_id, str) or not self.treg_id.strip():
            raise ValueError("treg_id must be non-empty string")
        if not isinstance(self.target_operation, str) or not self.target_operation.strip():
            raise ValueError("target_operation must be non-empty string")
        if not isinstance(self.toxicity_index, Fraction):
            raise TypeError("toxicity_index must be Fraction")
        if not isinstance(self.tau_threshold, Fraction):
            raise TypeError("tau_threshold must be Fraction")

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.treg_id == other.treg_id
            and self.target_operation == other.target_operation
            and (self.downgraded_authority == other.downgraded_authority)
            and (self.toxicity_index == other.toxicity_index)
            and (self.tau_threshold == other.tau_threshold)
            and (self.receipt_hash == other.receipt_hash)
            and (self.authority_effect == other.authority_effect)
        )

    def __hash__(self) -> int:
        return hash(
            (
                type(self),
                self.treg_id,
                self.target_operation,
                self.downgraded_authority,
                self.toxicity_index,
                self.tau_threshold,
                self.receipt_hash,
                self.authority_effect,
            )
        )
