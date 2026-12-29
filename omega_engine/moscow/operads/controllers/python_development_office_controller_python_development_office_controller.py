from __future__ import annotations
from omega_engine.moscow.operads.infrastructure.file_path_resolver import FilePathResolver

import sys
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Iterable, TextIO
from omega_engine.moscow.operads.application.python_development_office.project import ProjectScanner
from omega_engine.moscow.operads.application.python_development_office.quality_inventory import (
    PythonQualityInventoryGate,
    QualityInventoryDependencies,
)
from omega_engine.moscow.operads.application.python_development_office.rules.registry import RuleRegistry
from omega_engine_operations.domain.rop.result import Err, Result
from omega_engine.moscow.operads.domain.python_development_office.errors import SourceReadError
from omega_engine.moscow.operads.domain.python_development_office import ArchitectureConfig, ScanResult
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityPolicyLoadError,
)
from omega_engine.moscow.operads.infrastructure.bootstrap import (
    FileSystemPythonInventoryRepository,
    FileSystemSourceRepository,
    FileSystemTestExecutionReceiptRepository,
    RuffComplexityAnalyzer,
    SystemUtcClock,
    format_console_output,
    format_json_output,
    format_quality_receipt,
    format_quality_refusal,
    load_python_dev_config as load_config,
    load_quality_policy,
)


class PythonDevelopmentOfficeController:
    """Orchestrates codebase architecture scanning, rule evaluation, and output serialization."""

    def __init__(self, config: ArchitectureConfig | None = None) -> None:
        self.config = config or load_config()
        self.registry = RuleRegistry.create_default()

    def scan_targets(
        self,
        targets: Iterable[Path | str],
        arch_only: bool = False,
        pitfalls_only: bool = False,
        project_root: Path | None = None,
    ) -> Result[ScanResult, SourceReadError]:
        """Execute scan across specified directories and files."""
        scanner = ProjectScanner.create(
            config=self.config,
            registry=self.registry,
            project_root=project_root,
            sources=FileSystemSourceRepository(),
        )
        if scanner.is_err:
            return scanner
        return scanner.value.scan(targets=targets, arch_only=arch_only, pitfalls_only=pitfalls_only)

    def audit_and_render(self, request: AuditRenderRequest) -> int:
        """Execute scan and render formatted results to stream."""
        out_stream = request.stream if request.stream is not None else sys.stdout
        scanned = self.scan_targets(
            targets=request.targets,
            arch_only=request.arch_only,
            pitfalls_only=request.pitfalls_only,
            project_root=request.project_root,
        )
        if scanned.is_err:
            out_stream.write(
                json.dumps(
                    {
                        "status": "REFUSED",
                        "error": {"code": scanned.error.code, "message": scanned.error.message},
                    }
                )
                + "\n"
            )
            return 2
        result = scanned.value
        if request.as_json:
            out_stream.write(format_json_output(result) + "\n")
        else:
            format_console_output(result, stream=out_stream)
        has_errors = any((f.severity == "error" for f in result.findings))
        return 1 if has_errors else 0

    def quality_inventory_and_render(self, request: QualityInventoryRequest) -> int:
        """Execute the versioned fail-closed quality inventory and emit JSON."""
        out_stream = request.stream if request.stream is not None else sys.stdout
        try:
            policy, policy_bytes = load_quality_policy(request.policy_path)
        except QualityPolicyLoadError as exc:
            out_stream.write(format_quality_refusal(exc) + "\n")
            return 2
        gate = PythonQualityInventoryGate(
            QualityInventoryDependencies(
                paths=FilePathResolver(),
                project_root=request.project_root,
                policy=policy,
                policy_bytes=policy_bytes,
                sources=FileSystemPythonInventoryRepository(),
                complexity=RuffComplexityAnalyzer(),
                execution_receipts=FileSystemTestExecutionReceiptRepository(),
                clock=SystemUtcClock(),
            )
        )
        result = gate.run(request.target, receipt_directory=request.receipt_directory)
        if isinstance(result, Err):
            out_stream.write(format_quality_refusal(result.error) + "\n")
            return 2
        out_stream.write(format_quality_receipt(result.value) + "\n")
        return 0 if result.value.status == "STRUCTURAL_PASS" else 1


from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .audit_render_request import AuditRenderRequest
    from .quality_inventory_request import QualityInventoryRequest
