from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


@dataclass(frozen=True)
class IncumbentDecisionV1:
    experiment: str
    previous: str
    proposed: str
    selected: str
    selection: tuple[str, ...]
    confirmation: tuple[str, ...]
    reason: str
    schema: str = "oeop.harness-incumbent.v1"

    def __post_init__(self):
        if self.schema != "oeop.harness-incumbent.v1" or self.reason not in (
            "CONFIRMED_IMPROVEMENT",
            "RETAIN_INCUMBENT",
        ):
            raise ValueError("DECISION_SCHEMA_OR_REASON")
        for group in (self.selection, self.confirmation):
            if type(group) is not tuple:
                raise ValueError("DECISION_EVIDENCE_TUPLE_REQUIRED")
            for ref in group:
                require_digest(ref)
        for name in ("experiment", "previous", "proposed", "selected"):
            require_digest(getattr(self, name))
        if self.selected not in (self.previous, self.proposed):
            raise ValueError("FOREIGN_INCUMBENT")
        if self.reason == "RETAIN_INCUMBENT":
            if self.selected != self.previous:
                raise ValueError("RETAIN_INCUMBENT_MUST_SELECT_PREVIOUS")
        elif self.reason == "CONFIRMED_IMPROVEMENT":
            if self.selected != self.proposed:
                raise ValueError("CONFIRMED_IMPROVEMENT_MUST_SELECT_PROPOSED")
            if self.proposed == self.previous:
                raise ValueError("CONFIRMED_IMPROVEMENT_REQUIRES_NEW_PROPOSAL")
            if not self.selection or not self.confirmation:
                raise ValueError("FRESH_CONFIRMATION_REQUIRED")
            if set(self.selection) & set(self.confirmation):
                raise ValueError("CONFIRMATION_RECEIPTS_MUST_BE_DISJOINT")
