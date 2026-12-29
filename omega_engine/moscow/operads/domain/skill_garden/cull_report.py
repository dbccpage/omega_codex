from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime
from typing import Any, NamedTuple


class CullReport(NamedTuple):
    refusals: tuple[str, ...]
    candidates: tuple[dict[str, Any], ...]
    exempt: tuple[dict[str, Any], ...]
    in_grace: tuple[dict[str, Any], ...]
    used_recently: tuple[dict[str, Any], ...]
    roster_size: int
    span_days: float

    @property
    def refused(self) -> bool:
        return bool(self.refusals)
