"""Port for workflow graph runtime validation."""

from __future__ import annotations

from abc import ABC, abstractmethod
from typing import Any, Mapping

from omega_engine_operations.domain.rop.result import Result


class WorkflowValidationRuntimePort(ABC):
    @abstractmethod
    def invoke_runtime(
        self, action: str, payload: Mapping[str, Any]
    ) -> Result[Any, Any]:
        """Invoke the runtime to validate workflow graphs."""
        pass
