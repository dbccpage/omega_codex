from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping
from .evidence_observations_support import (
    RECORDED_SCHEMA,
    classify_residual_observation,
    classify_residual_rows,
)
from .residual_observation import ResidualObservation


@dataclass(frozen=True)
class RecordedResidualObservation(ResidualObservation):
    """Content-addressed scalar observation; still not an independent certificate."""
