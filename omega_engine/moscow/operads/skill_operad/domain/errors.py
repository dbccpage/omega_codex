from __future__ import annotations

"""Domain errors and Railway-Oriented Programming (ROP) result primitives.

Single Result monad for the operad package. Root modules must re-export these
symbols rather than defining parallel Success/Failure types.

AuthorityEffect: None.
"""
from omega_engine.moscow.operads.domain.domain_error import DomainError
from dataclasses import dataclass
from typing import Any, Callable, Generic, TypeVar, Union
from .errors_support import T
from .errors_support import E
from .errors_support import U
from .invalid_colour_error import InvalidColourError
from .ill_typed_composition_error import IllTypedCompositionError
from .arity_mismatch_error import ArityMismatchError
from .missing_unit_error import MissingUnitError
from .slice_violation_error import SliceViolationError
from .invariant_violation_error import InvariantViolationError
