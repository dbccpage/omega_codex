from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


class ResearchEvaluationPort(Protocol):
    def evaluate(
        self, candidate: HarnessCandidateV1, *, panel: str, occurrence: str, phase: str
    ) -> Result[tuple[EvaluationReceiptV1, ...], AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .evaluation_receipt_v1 import EvaluationReceiptV1
    from .harness_candidate_v1 import HarnessCandidateV1
