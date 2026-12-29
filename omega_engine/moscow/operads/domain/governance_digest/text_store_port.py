"""Fallible canonical and mirror text operations."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .governance_storage_error import GovernanceStorageError


class TextStore(Protocol):
    def read(self, relative_path: str) -> Result[str | None, GovernanceStorageError]: ...
    def write(self, relative_path: str, text: str) -> Result[None, GovernanceStorageError]: ...
