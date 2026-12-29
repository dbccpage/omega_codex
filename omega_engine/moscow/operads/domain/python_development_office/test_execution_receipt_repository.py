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


class TestExecutionReceiptRepository(Protocol):
    """Port for loading untrusted execution receipts without running commands."""

    def load(
        self, receipt_directory: str
    ) -> Result[tuple[TestExecutionReceipt, ...], QualityInventoryExecutionError]: ...
