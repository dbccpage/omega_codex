from __future__ import annotations

from typing import Protocol, Sequence
from omega_engine_operations.domain.rop.result import Result
from omega_engine.moscow.operads.domain.python_development_office.antipattern_finding import (
    AntipatternFinding,
)
from omega_engine.moscow.operads.domain.python_development_office.errors import SourceReadError
from omega_engine.moscow.operads.domain.python_development_office.module_info import ModuleInfo
from omega_engine.moscow.operads.domain.python_development_office.scan_result import ScanResult


class AstScannerProtocol(Protocol):
    """Abstract interface for parsing Python source files and extracting AST metadata."""

    def scan_file(self, path: str) -> ModuleInfo: ...

    def scan_tree(self, repo_root: str) -> list[ModuleInfo]: ...
