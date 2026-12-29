"""Adapter connecting WorkflowValidationRuntimePort to RustSymbolGameHost."""

from __future__ import annotations

from typing import Any, Mapping

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Result
from ...application.ports.workflow_validation_port import WorkflowValidationRuntimePort


class NativeWorkflowHostAdapter(WorkflowValidationRuntimePort):
    def __init__(self, host: Any = None) -> None:
        self._host = host if host is not None else RustSymbolGameHost()

    def invoke_runtime(
        self, action: str, payload: Mapping[str, Any]
    ) -> Result[Any, Any]:
        return self._host.invoke_runtime(action, payload)
