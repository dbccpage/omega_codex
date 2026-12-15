"""Raised when an operadic component violates its declared polarity or role contract."""
from __future__ import annotations
from .pfp_operad_error import OperadError

class OperadRoleViolationError(OperadError):
    """Raised when an operadic component violates its declared polarity or role contract."""
