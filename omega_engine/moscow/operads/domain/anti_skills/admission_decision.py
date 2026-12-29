"""HumanAntiSkillAdmissionDecisionV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .constants import AUTHORITY_EFFECT_NONE
from .wire_schemas import (
    HUMAN_DECISION_SCHEMA_V1,
    _digest,
    _exact_object,
    _identifier,
    _semantic_id,
    _text,
)


@dataclass(frozen=True, slots=True)
class HumanAntiSkillAdmissionDecisionV1:
    reviewer_identity: str
    spec_digest: str
    evaluation_receipt_id: str
    decision: str
    approval_reference: str
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = HUMAN_DECISION_SCHEMA_V1
    decision_id: str = ""

    def __post_init__(self) -> None:
        _identifier(self.reviewer_identity, "reviewer_identity")
        _digest(self.spec_digest, "spec_digest")
        _digest(self.evaluation_receipt_id, "evaluation_receipt_id")
        if self.decision not in {"APPROVE", "REJECT"}:
            raise ValueError("human admission decision is not closed")
        _digest(self.approval_reference, "approval_reference")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("human admission decision authority_effect must be None")
        if self.schema_version != HUMAN_DECISION_SCHEMA_V1:
            raise ValueError("unsupported human admission decision schema")
        expected = _semantic_id(HUMAN_DECISION_SCHEMA_V1, self._payload())
        if self.decision_id and self.decision_id != expected:
            raise ValueError("decision_id does not match canonical content")
        object.__setattr__(self, "decision_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "reviewer_identity": self.reviewer_identity,
            "spec_digest": self.spec_digest,
            "evaluation_receipt_id": self.evaluation_receipt_id,
            "decision": self.decision,
            "approval_reference": self.approval_reference,
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "decision_id": self.decision_id}

    @classmethod
    def from_dict(cls, value: Any) -> "HumanAntiSkillAdmissionDecisionV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "reviewer_identity",
                    "spec_digest",
                    "evaluation_receipt_id",
                    "decision",
                    "approval_reference",
                    "authority_effect",
                    "schema_version",
                    "decision_id",
                }
            ),
            "human anti-skill admission decision",
        )
        return cls(
            reviewer_identity=_identifier(
                wire["reviewer_identity"], "reviewer_identity"
            ),
            spec_digest=_digest(wire["spec_digest"], "spec_digest"),
            evaluation_receipt_id=_digest(
                wire["evaluation_receipt_id"], "evaluation_receipt_id"
            ),
            decision=_text(wire["decision"], "decision"),
            approval_reference=_digest(
                wire["approval_reference"], "approval_reference"
            ),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            decision_id=_digest(wire["decision_id"], "decision_id"),
        )
