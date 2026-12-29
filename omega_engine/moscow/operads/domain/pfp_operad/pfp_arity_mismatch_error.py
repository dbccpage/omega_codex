"""Raised when an operation's inputs do not match its declared arity."""
from __future__ import annotations
from .pfp_operad_error import OperadError

class ArityMismatchError(OperadError):
    """Raised when an operation's inputs do not match its declared arity."""
