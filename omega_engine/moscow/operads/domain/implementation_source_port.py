"""OEOP implementation custody input; snapshots are ordered relative names and bytes."""

from typing import Protocol
from omega_engine_operations.domain.rop.result import Result
from .implementation_source_error import ImplementationSourceError


class ImplementationSourcePort(Protocol):
    def read_group(
        self, group: str
    ) -> Result[tuple[tuple[str, bytes], ...], ImplementationSourceError]: ...
