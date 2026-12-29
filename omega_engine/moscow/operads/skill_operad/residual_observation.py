from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping
from .evidence_observations_support import (
    RECORDED_SCHEMA,
    classify_residual_observation,
    classify_residual_rows,
)


@dataclass(frozen=True)
class ResidualObservation:
    skill_id: str
    run_id: str
    phi_before: float
    phi_after: float
    classification: str
    source_index: int

    @property
    def observed_delta(self) -> float:
        return self.phi_after - self.phi_before

    @property
    def observed_decrease(self) -> bool:
        return self.phi_after < self.phi_before

    @property
    def supports_contractivity(self) -> bool:
        return False

    @property
    def supports_equivalence(self) -> bool:
        return False

    @property
    def supports_promotion(self) -> bool:
        return False
