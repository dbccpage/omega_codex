from __future__ import annotations
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityInventoryExecutionError,
)
from datetime import datetime
from typing import Protocol, Sequence
from omega_engine.moscow.operads.domain.python_development_office.test_execution_receipt import (
    TestExecutionReceipt,
)


class ComplexityAnalyzer(Protocol):
    """External McCabe analyzer boundary."""

    def c901_findings(
        self, target: str, maximum: int
    ) -> Result[tuple[tuple[str, int, str], ...], QualityInventoryExecutionError]: ...
