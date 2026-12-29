from __future__ import annotations

import hashlib
import json
from contextlib import AbstractContextManager
from dataclasses import asdict, dataclass
from typing import Iterable, Protocol, Sequence
from .ports import ArtifactLocation, HarvestVaultPort
from .learning_support import (
    KINDS,
    LEARNER_VERSION,
    OUTCOMES,
    artifact_text_digest,
    canonical,
    digest,
)
from .parent_budget import ParentBudget


@dataclass(frozen=True)
class CallerContext:
    provider: str
    model: str
    budget_reference: str
    budget: ParentBudget

    def require_available(self) -> None:
        from .learning_blocked import LearningBlocked

        if not self.provider or not self.model or (not self.budget_reference):
            raise LearningBlocked("CALLER_CONFIGURATION_MISSING")
        if self.budget.remaining_microusd <= 0:
            raise LearningBlocked("PARENT_BUDGET_EXHAUSTED")
