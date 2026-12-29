from __future__ import annotations

"""
Coloured Planar Non-symmetric Operad Aggregate Root.
=========================================

Enforces multi-coloured operad axioms, unit laws, type-safe composition,
non-symmetric planar composition and agent capability slices.

AuthorityEffect: None.
"""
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
from .agent_slice import AgentSlice
from .coloured_operad import ColouredOperad
