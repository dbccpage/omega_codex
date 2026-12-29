"""Raised when an agent or morphism operates outside its licensed capability slice."""
from __future__ import annotations
from .pfp_operad_error import OperadError

class SliceViolationError(OperadError):
    """Raised when an agent or morphism operates outside its licensed capability slice."""
