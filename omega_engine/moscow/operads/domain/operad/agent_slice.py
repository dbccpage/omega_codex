from __future__ import annotations

from dataclasses import dataclass, field
from typing import Sequence
from .colours import ADMITTED_FINITE_COLOURS, Colour, ColourSignature
from .errors import (
    ArityMismatchError,
    DomainError,
    IllTypedCompositionError,
    InvalidColourError,
    MissingUnitError,
    SliceViolationError,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .operation import OperationId, OperationSignature


@dataclass
class AgentSlice:
    """A capability slice restricting an agent to a typed subset of operad operations."""

    agent_id: str
    licensed_operations: set[str]
    allowed_sources: set[str] = field(default_factory=set)
    allowed_targets: set[str] = field(default_factory=set)
