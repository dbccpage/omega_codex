from __future__ import annotations

from datetime import datetime
from typing import Protocol, Sequence
from omega_engine.moscow.operads.domain.python_development_office.test_execution_receipt import (
    TestExecutionReceipt,
)


class UtcClock(Protocol):
    """Clock boundary used for deterministic freshness decisions."""

    def now(self) -> datetime: ...
