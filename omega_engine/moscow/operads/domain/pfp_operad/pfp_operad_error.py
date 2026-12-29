"""Base domain error for PFP operad operations."""
from __future__ import annotations

class OperadError(Exception):
    """Base domain error for operad operations."""

    def __init__(self, message: str) -> None:
        super().__init__(message)
        self.message = message

    def __repr__(self) -> str:
        return f"{self.__class__.__name__}({self.message!r})"
