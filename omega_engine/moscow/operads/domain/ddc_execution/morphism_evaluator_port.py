"""An evaluator consumes prepared bytes and declares its execution contract."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .evaluator_descriptor import EvaluatorDescriptor
from .evaluation_outcome import EvaluationOutcome
from .evidence_trace_report import EvidenceTraceReport
from .input_snapshot import InputSnapshot
from .operad_domain_error import OperadDomainError


class MorphismEvaluatorPort(Protocol):
    def describe(self, skill_id: str) -> Result[EvaluatorDescriptor, OperadDomainError]: ...
    def evaluate(
        self,
        skill_id: str,
        inputs: tuple[InputSnapshot, ...],
        output_hint: str | None = None,
        *,
        history: EvidenceTraceReport | None = None,
    ) -> Result[EvaluationOutcome, OperadDomainError]: ...
