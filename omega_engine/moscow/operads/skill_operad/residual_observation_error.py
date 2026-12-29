from __future__ import annotations

from dataclasses import dataclass
import math
from typing import Any, Mapping
from .evidence_observations_support import (
    RECORDED_SCHEMA,
    classify_residual_observation,
    classify_residual_rows,
)


class ResidualObservationError(ValueError):
    """A diagnostic row is malformed and cannot even be replayed as an observation."""
