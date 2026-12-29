from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


@dataclass(frozen=True)
class EvaluationReceiptV1:
    experiment: str
    source: str
    candidate: str
    parent: str
    checker: str
    split: str
    model: str
    configuration: str
    budget_id: str
    occurrence: str
    task: str
    family: str
    phase: str
    repetition: int
    reply: str
    public_pass: bool
    private_pass: bool
    status: str
    cost: int
    evidence: tuple[str, ...]
    schema: str = "oeop.harness-evaluation.v1"

    def __post_init__(self):
        if self.schema != "oeop.harness-evaluation.v1" or self.phase not in PHASE_CAPS:
            raise ValueError("EVALUATION_SCHEMA_OR_PHASE")
        if any(
            (
                type(v) is not str or not v
                for v in (self.model, self.budget_id, self.occurrence, self.task, self.family)
            )
        ):
            raise ValueError("EVALUATION_IDENTITY_REQUIRED")
        if type(self.evidence) is not tuple:
            raise ValueError("EVIDENCE_TUPLE_REQUIRED")
        for ref in self.evidence:
            require_digest(ref)
        for name in (
            "experiment",
            "source",
            "candidate",
            "parent",
            "checker",
            "split",
            "configuration",
            "reply",
        ):
            require_digest(getattr(self, name))
        for name in ("public_pass", "private_pass"):
            if type(getattr(self, name)) is not bool:
                raise ValueError("EXACT_BOOLEAN_REQUIRED")
        if (
            type(self.cost) is not int
            or self.cost < 0
            or type(self.repetition) is not int
            or (self.repetition < 0)
        ):
            raise ValueError("EXACT_NONNEGATIVE_REQUIRED")
        if self.status not in (
            "HOST_ACCEPTED",
            "TYPED_REFUSAL",
            "EXECUTION_ERROR",
            "INFRASTRUCTURE_ERROR",
            "INCOMPLETE",
            "FIXTURE_VERIFIED",
        ):
            raise ValueError("EVALUATION_STATUS")
        if self.private_pass and (
            not self.evidence or self.status not in ("HOST_ACCEPTED", "FIXTURE_VERIFIED")
        ):
            raise ValueError("SUCCESS_REQUIRES_MEASURED_EVIDENCE")

    @property
    def receipt_id(self):
        return digest(self.to_dict())

    def to_dict(self):
        return {**vars(self), "evidence": list(self.evidence)}
