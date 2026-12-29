"""Outbound workflow graph validation boundary."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .workflow_runtime_error import WorkflowRuntimeError


class WorkflowRuntimePort(Protocol):
    def validate_graph(self, payload: dict) -> Result[dict, WorkflowRuntimeError]: ...
