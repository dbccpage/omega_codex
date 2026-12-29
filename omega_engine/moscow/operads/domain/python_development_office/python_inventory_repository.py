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


class PythonInventoryRepository(Protocol):
    """Source acquisition boundary for deterministic inventory scans."""

    def discover_python(
        self, target: str, excluded_directories: Sequence[str]
    ) -> Result[tuple[str, ...], QualityInventoryExecutionError]: ...

    def read_text(self, path: str) -> Result[str, QualityInventoryExecutionError]: ...
