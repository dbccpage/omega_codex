"""Read-only declaration and authorization port."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .operad_domain_error import OperadDomainError
from .operad_operation import OperadOperation


class OperadRegistryPort(Protocol):
    def resolve_operation(self, skill_id: str) -> Result[OperadOperation, OperadDomainError]: ...
    def check_agent_license(
        self, agent_id: str | None, skill_id: str
    ) -> Result[None, OperadDomainError]: ...
