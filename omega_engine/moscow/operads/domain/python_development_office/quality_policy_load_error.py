from __future__ import annotations

from omega_engine.moscow.operads.domain.operad.errors import DomainError
from .python_quality_gate_error import PythonQualityGateError


class QualityPolicyLoadError(PythonQualityGateError):
    """The versioned policy could not be loaded or validated."""

    def __init__(self, detail: str) -> None:
        super().__init__("POLICY_LOAD_ERROR", detail)
