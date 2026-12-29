from __future__ import annotations

import collections
import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, NamedTuple
from omega_engine.moscow.operads.infrastructure.skill_garden.usage_ledger import (
    garden_roster,
    ledger_span,
    load_usage_events,
)
from .skill_memory_support import (
    COHORT_REL,
    HEADER,
    INVOCATION_FLOOR,
    MAX_BYTES,
    MAX_LINES,
    MEMORY_NAME,
    MIN_COHORT,
    MIN_LEDGER_DAYS,
    SKILLS_REL,
    _trim,
    append_memory,
    invocation_counts,
    memory_path,
    read_memory,
    record_cohort,
    select,
)


class Selection(NamedTuple):
    granted: tuple[str, ...]
    control: tuple[str, ...]
    refusals: tuple[str, ...]
    counts: dict[str, int]
    span_days: float

    @property
    def refused(self) -> bool:
        return bool(self.refusals)
