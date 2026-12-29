from __future__ import annotations

"""Ports used by the Python quality inventory application service."""
from datetime import datetime
from typing import Protocol, Sequence
from omega_engine.moscow.operads.domain.python_development_office.test_execution_receipt import (
    TestExecutionReceipt,
)
from .python_inventory_repository import PythonInventoryRepository
from .complexity_analyzer import ComplexityAnalyzer
from .test_execution_receipt_repository import TestExecutionReceiptRepository
from .utc_clock import UtcClock
