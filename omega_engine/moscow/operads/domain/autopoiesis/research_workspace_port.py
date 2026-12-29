from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


class ResearchWorkspacePort(Protocol):
    def retain(self, candidate: HarnessCandidateV1) -> Result[str, AutopoiesisError]: ...

    def load(self, candidate_id: str) -> Result[HarnessCandidateV1, AutopoiesisError]: ...


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .harness_candidate_v1 import HarnessCandidateV1
