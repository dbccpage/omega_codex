"""Register the workflow-graph validator on import.

Domain audits call the registered validator. This module is the composition root.
"""

from __future__ import annotations

from pathlib import Path
from typing import Any

from omega_engine_operations.domain.cicd.workflow_graph_audit import (
    WorkflowHostFailure,
    register_workflow_validator,
)
from omega_engine.moscow.operads.infrastructure.workflow_loader import (
    WorkflowError,
    unknown_operations,
    validate_all,
)


def _validate(directory: Path) -> tuple[tuple[Any, ...], tuple[str, ...]]:
    try:
        reports = validate_all(directory)
    except WorkflowError as exc:
        raise WorkflowHostFailure(str(exc)) from exc
    return reports, tuple(unknown_operations(reports))


register_workflow_validator(_validate)


def run_module_shadow_scan(argv: list[str] | None = None) -> int:
    """Bind disk ports and run the domain shadow scan."""
    from omega_engine_operations.domain.cicd.disk_binding import install_disk_ports
    from omega_engine_operations.domain.cicd.module_shadow_scan import main as domain_main
    from omega_engine_operations.infrastructure.cicd.filesystem_text import (
        FilesystemByteReader,
        FilesystemTextReader,
        FilesystemTextWriter,
    )

    install_disk_ports(
        reader=FilesystemTextReader(),
        writer=FilesystemTextWriter(),
        byte_reader=FilesystemByteReader(),
    )
    return domain_main(argv)


if __name__ == "__main__":
    raise SystemExit(run_module_shadow_scan())
