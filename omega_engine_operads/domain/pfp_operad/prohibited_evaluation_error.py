"""Raised when a corrective repair morphism (O_repair) attempts to evaluate correctness."""
from __future__ import annotations
from .pfp_operad_error import OperadError

class ProhibitedEvaluationError(OperadError):
    """Raised when a corrective repair morphism (O_repair) attempts to evaluate correctness."""
