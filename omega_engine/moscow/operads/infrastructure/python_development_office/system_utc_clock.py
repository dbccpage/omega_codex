from __future__ import annotations

import json
from datetime import datetime, timezone
from pathlib import Path
from typing import Any
from omega_engine.moscow.operads.domain.python_development_office.test_execution_receipt import (
    TestExecutionReceipt,
)
from .test_execution_receipts_support import (
    _integer,
    _optional_number,
    _parse_receipt,
    _string,
    _string_tuple,
    _timestamp,
)


class SystemUtcClock:
    """Production UTC clock adapter."""

    def now(self) -> datetime:
        return datetime.now(timezone.utc)
