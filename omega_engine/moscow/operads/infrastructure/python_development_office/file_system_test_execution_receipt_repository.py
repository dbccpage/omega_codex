from __future__ import annotations
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityInventoryExecutionError,
)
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


class FileSystemTestExecutionReceiptRepository:
    """Load versioned JSON receipts without executing their recorded commands."""

    def _load(self, receipt_directory: str) -> tuple[TestExecutionReceipt, ...]:
        root = Path(receipt_directory)
        if not root.exists():
            return ()
        if root.is_symlink() or not root.is_dir():
            raise ValueError(f"test receipt path must be a real directory: {root}")
        receipts: list[TestExecutionReceipt] = []
        for path in sorted(root.iterdir()):
            if path.suffix != ".json":
                continue
            if path.is_symlink() or not path.is_file():
                raise ValueError(f"test receipt must be a regular JSON file: {path}")
            receipts.append(_parse_receipt(path))
        return tuple(receipts)

    def load(
        self, receipt_directory: str
    ) -> Result[tuple[TestExecutionReceipt, ...], QualityInventoryExecutionError]:
        try:
            return Ok(self._load(receipt_directory))
        except (OSError, UnicodeError, ValueError) as exc:
            return Err(QualityInventoryExecutionError(str(exc)))
