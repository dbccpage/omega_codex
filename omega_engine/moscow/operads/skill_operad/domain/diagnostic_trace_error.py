"""Owned failures for diagnostic arrays, separate from mirrored reports."""

from omega_engine.moscow.operads.domain.domain_error import DomainError


class DiagnosticTraceError(DomainError):
    """A rejected diagnostic write with its original code and message."""
