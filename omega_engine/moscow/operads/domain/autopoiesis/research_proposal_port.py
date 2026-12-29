from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


class ResearchProposalPort(Protocol):
    def propose(
        self,
        incumbent: HarnessCandidateV1,
        *,
        occurrence: str,
        evidence: tuple[EvaluationReceiptV1, ...],
        phase: str,
    ) -> HarnessCandidateV1: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .evaluation_receipt_v1 import EvaluationReceiptV1
    from .harness_candidate_v1 import HarnessCandidateV1
