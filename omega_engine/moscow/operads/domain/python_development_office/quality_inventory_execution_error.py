from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .python_quality_gate_error import PythonQualityGateError


class QualityInventoryExecutionError(PythonQualityGateError):
    """A required source or analyzer boundary failed."""

    def __init__(self, detail: str) -> None:
        super().__init__("INVENTORY_EXECUTION_ERROR", detail)
