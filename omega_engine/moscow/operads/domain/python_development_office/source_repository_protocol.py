from __future__ import annotations

from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from omega_engine.moscow.operads.domain.python_development_office.antipattern_finding import (
    AntipatternFinding,
)
from omega_engine.moscow.operads.domain.python_development_office.errors import SourceReadError
from omega_engine.moscow.operads.domain.python_development_office.module_info import ModuleInfo
from omega_engine.moscow.operads.domain.python_development_office.scan_result import ScanResult


class SourceRepositoryProtocol(Protocol):
    """Filesystem-independent source acquisition boundary."""

    def current_directory(self) -> Result[str, SourceReadError]: ...

    def resolve_path(self, path: str, project_root: str) -> Result[str, SourceReadError]: ...

    def discover(
        self, targets: Sequence[str], project_root: str
    ) -> Result[tuple[str, ...], SourceReadError]: ...

    def read_source(self, path: str) -> Result[str, SourceReadError]: ...
