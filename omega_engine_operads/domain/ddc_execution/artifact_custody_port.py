"""Output custody is an infrastructure boundary."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .operad_domain_error import OperadDomainError


class ArtifactCustodyPort(Protocol):
    def verify(self, path: str, sha256: str) -> Result[None, OperadDomainError]: ...
