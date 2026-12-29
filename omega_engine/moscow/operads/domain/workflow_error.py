from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute
from .workflow_graph_support import (
    REQUIRED_WORKFLOW_KEYS,
    _pipeline_step,
    _require_keys,
    unknown_operations,
    validate_workflow,
)


class WorkflowError(DomainError, RuntimeError):
    """A typed refusal naming which workflow rule failed."""

    def __init__(self, code: str, message: str) -> None:
        super().__init__(f"{code}: {message}")
        self.code = code
