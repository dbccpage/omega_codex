from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, NamedTuple


class CullPolicy(NamedTuple):
    window_days: int
    sensor_epoch: datetime
    minimum_ledger_days: int
    new_skill_grace_days: int
    max_candidate_fraction: float
    exempt: dict[str, str]
    approved_by: str
    approved_at: str
