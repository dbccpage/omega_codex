from __future__ import annotations

from dataclasses import dataclass
import json
from typing import Protocol
from omega_engine.moscow.operads.domain.autopoiesis.learning import digest
from .research_support import ALLOWED_FILES, PHASE_CAPS, require_digest


@dataclass(frozen=True)
class ExperimentSpecV1:
    campaign_id: str
    source: str
    checker: str
    split: str
    budget_id: str
    configuration: str
    inner_model: str = "claude-haiku-5-5"
    outer_model: str = "claude-sonnet-5-5"
    ceiling: int = 40000000
    schema: str = "oeop.harness-experiment.v1"

    def __post_init__(self):
        for value in (self.source, self.checker, self.split, self.configuration):
            require_digest(value)
        if self.schema != "oeop.harness-experiment.v1":
            raise ValueError("EXPERIMENT_SCHEMA")
        if (
            type(self.campaign_id) is not str
            or not self.campaign_id
            or self.budget_id != self.campaign_id
        ):
            raise ValueError("ORIGINAL_BUDGET_REQUIRED")
        if type(self.ceiling) is not int or self.ceiling != sum(PHASE_CAPS.values()):
            raise ValueError("CAMPAIGN_CEILING_FIXED")
        if (self.inner_model, self.outer_model) != ("claude-haiku-5-5", "claude-sonnet-5-5"):
            raise ValueError("CAMPAIGN_MODELS_FIXED")

    def to_dict(self):
        return dict(vars(self))

    @property
    def experiment_id(self):
        return digest(self.to_dict())
