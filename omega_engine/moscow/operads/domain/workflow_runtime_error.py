"""Expected refusals from the workflow validation runtime."""

from .domain_error import DomainError


class WorkflowRuntimeError(DomainError):
    """A runtime refusal retaining its code and diagnostic message."""
