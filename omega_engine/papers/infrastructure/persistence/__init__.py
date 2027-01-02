"""Persistence and Content-Addressed Storage Adapters."""

from .deposit_envelope_builder import DepositEnvelopeBuilder
from .merkle_tape import MerkleTapeStorage

__all__ = ["MerkleTapeStorage", "DepositEnvelopeBuilder"]
