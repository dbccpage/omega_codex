"""Lifecycle progression enum for a morphism run.

AuthorityEffect: None.
"""

from __future__ import annotations

from enum import Enum


class MorphismInvocationState(str, Enum):
    """Lifecycle progression of a morphism run."""

    INITIALIZED = "INITIALIZED"
    INPUTS_VALIDATED = "INPUTS_VALIDATED"
    EVALUATED = "EVALUATED"
    COMPLETED = "COMPLETED"
    REFUSED = "REFUSED"
    FAILED = "FAILED"
