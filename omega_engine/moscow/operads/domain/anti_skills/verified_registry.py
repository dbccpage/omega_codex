"""VerifiedAntiSkillRegistryV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .admission_decision import HumanAntiSkillAdmissionDecisionV1
from .anti_skill_spec import AntiSkillSpecV2
from .constants import AUTHORITY_EFFECT_NONE
from .evaluation_receipt import AntiSkillEvaluationReceiptV2
from .wire_schemas import (
    MAX_ANTI_SKILL_ITEMS,
    VERIFIED_REGISTRY_SCHEMA_V1,
    _digest,
    _exact_object,
    _semantic_id,
    _text,
)


@dataclass(frozen=True, slots=True)
class VerifiedAntiSkillRegistryV1:
    specs: tuple[AntiSkillSpecV2, ...]
    evaluation_receipts: tuple[AntiSkillEvaluationReceiptV2, ...]
    admission_decisions: tuple[HumanAntiSkillAdmissionDecisionV1, ...]
    verifier_implementation_digest: str
    authority_effect: str = AUTHORITY_EFFECT_NONE
    schema_version: str = VERIFIED_REGISTRY_SCHEMA_V1
    registry_id: str = ""

    def __post_init__(self) -> None:
        for label, values, expected_type in (
            ("specs", self.specs, AntiSkillSpecV2),
            (
                "evaluation_receipts",
                self.evaluation_receipts,
                AntiSkillEvaluationReceiptV2,
            ),
            (
                "admission_decisions",
                self.admission_decisions,
                HumanAntiSkillAdmissionDecisionV1,
            ),
        ):
            if type(values) is not tuple or any(
                type(item) is not expected_type for item in values
            ):
                raise TypeError(f"{label} must be an exact typed tuple")
            if len(values) > MAX_ANTI_SKILL_ITEMS:
                raise ValueError(f"{label} exceeds the item limit")
        if tuple(sorted(self.specs, key=lambda item: item.spec_id)) != self.specs:
            raise ValueError("verified registry specs must be sorted")
        if not (
            len(self.specs)
            == len(self.evaluation_receipts)
            == len(self.admission_decisions)
        ):
            raise ValueError("verified registry evidence is not one-to-one")
        receipts_by_spec = {
            receipt.spec_digest: receipt for receipt in self.evaluation_receipts
        }
        decisions_by_spec = {
            decision.spec_digest: decision for decision in self.admission_decisions
        }
        if len(receipts_by_spec) != len(self.evaluation_receipts):
            raise ValueError("verified registry duplicates an evaluation spec digest")
        if len(decisions_by_spec) != len(self.admission_decisions):
            raise ValueError("verified registry duplicates a decision spec digest")
        for spec in self.specs:
            receipt = receipts_by_spec.get(spec.spec_digest)
            decision = decisions_by_spec.get(spec.spec_digest)
            if receipt is None or decision is None:
                raise ValueError("verified registry omits spec evidence")
            if receipt.outcome != "COMPUTED_PASS":
                raise ValueError(
                    "verified registry contains failed evaluation evidence"
                )
            if decision.decision != "APPROVE":
                raise ValueError("verified registry contains a non-approval decision")
            if decision.evaluation_receipt_id != receipt.receipt_id:
                raise ValueError("verified registry decision and receipt differ")
        _digest(self.verifier_implementation_digest, "verifier_implementation_digest")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            raise ValueError("verified registry authority_effect must be None")
        if self.schema_version != VERIFIED_REGISTRY_SCHEMA_V1:
            raise ValueError("unsupported verified registry schema")
        expected = _semantic_id(VERIFIED_REGISTRY_SCHEMA_V1, self._payload())
        if self.registry_id and self.registry_id != expected:
            raise ValueError("registry_id does not match canonical content")
        object.__setattr__(self, "registry_id", expected)

    def _payload(self) -> dict[str, Any]:
        return {
            "specs": [spec.to_dict() for spec in self.specs],
            "evaluation_receipts": [
                receipt.to_dict() for receipt in self.evaluation_receipts
            ],
            "admission_decisions": [
                decision.to_dict() for decision in self.admission_decisions
            ],
            "verifier_implementation_digest": self.verifier_implementation_digest,
            "authority_effect": self.authority_effect,
            "schema_version": self.schema_version,
        }

    def to_dict(self) -> dict[str, Any]:
        return {**self._payload(), "registry_id": self.registry_id}

    @classmethod
    def from_dict(cls, value: Any) -> "VerifiedAntiSkillRegistryV1":
        wire = _exact_object(
            value,
            frozenset(
                {
                    "specs",
                    "evaluation_receipts",
                    "admission_decisions",
                    "verifier_implementation_digest",
                    "authority_effect",
                    "schema_version",
                    "registry_id",
                }
            ),
            "verified anti-skill registry",
        )
        for field in ("specs", "evaluation_receipts", "admission_decisions"):
            if type(wire[field]) is not list:
                raise ValueError(f"{field} must be an exact JSON array")
        return cls(
            specs=tuple(AntiSkillSpecV2.from_dict(item) for item in wire["specs"]),
            evaluation_receipts=tuple(
                AntiSkillEvaluationReceiptV2.from_dict(item)
                for item in wire["evaluation_receipts"]
            ),
            admission_decisions=tuple(
                HumanAntiSkillAdmissionDecisionV1.from_dict(item)
                for item in wire["admission_decisions"]
            ),
            verifier_implementation_digest=_digest(
                wire["verifier_implementation_digest"],
                "verifier_implementation_digest",
            ),
            authority_effect=_text(wire["authority_effect"], "authority_effect"),
            schema_version=_text(wire["schema_version"], "schema_version"),
            registry_id=_digest(wire["registry_id"], "registry_id"),
        )
