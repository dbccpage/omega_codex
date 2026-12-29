"""ExperimentSpecV1 domain model.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any

from .campaign_profile import PHASE_CAPS, require_digest
from .learning_common import digest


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
    ceiling: int = 40_000_000
    schema: str = "oeop.harness-experiment.v1"

    def __post_init__(self) -> None:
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

    def to_dict(self) -> dict[str, Any]:
        return dict(vars(self))

    @property
    def experiment_id(self) -> str:
        return digest(self.to_dict())


__all__ = ["ExperimentSpecV1"]
