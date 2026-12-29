from __future__ import annotations

from typing import Any, Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from .errors import OperadDomainError
from .execution import EvaluationOutcome
from .tape import OperadCompositionReceipt
from .value_objects import EvidenceTraceReport, ExecutionRunRecord, OperadOperation


class DdcTapeParserPort(Protocol):
    def parse(
        self, source: str | Sequence[dict[str, Any]]
    ) -> Result[OperadCompositionReceipt, OperadDomainError]: ...
