"""Failures of the implementation-source custody contract."""

from .domain_error import DomainError


class ImplementationSourceError(DomainError):
    """Bounded manifest or implementation bytes could not be verified."""
