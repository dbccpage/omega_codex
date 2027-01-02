"""Thin CLI. Prints a receipt or a refusal code. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import sys
from pathlib import Path
from typing import Any

from omega_engine_cognitive_operations.controllers.examine import to_command
from omega_engine_cognitive_operations.domain.refusal import RefusalCode
from omega_engine_cognitive_operations.infrastructure.binding_catalog import (
    FilesystemBindingCatalog,
)
from omega_engine_cognitive_operations.infrastructure.filesystem_reader import (
    FilesystemSubjectReader,
)
from omega_engine_cognitive_operations.infrastructure.jsonl_ledger import JsonlLedger
from omega_engine_cognitive_operations.infrastructure.memory_ledger import MemoryLedger
from omega_engine_cognitive_operations.infrastructure.probes.dispatch import DispatchRunner
from omega_engine_cognitive_operations.use_cases.run_bout import execute


def _woland_unavailable(script: str, cause: str) -> int:
    print(script, end="" if not script or script.endswith("\n") else "\n", file=sys.stderr)
    print(f"{RefusalCode.EXECUTION_UNAVAILABLE.value}: {cause}", file=sys.stderr)
    print(RefusalCode.EXECUTION_UNAVAILABLE.value)
    return 1


def main(argv: list[str] | None = None, service: Any = None) -> int:
    parser = argparse.ArgumentParser(prog="cognitive-operations")
    parser.add_argument("--kind", required=True)
    parser.add_argument("--path", required=True)
    parser.add_argument("--probe", action="append")
    parser.add_argument("--ledger-dir")
    parser.add_argument("--root", default=".")
    args = parser.parse_args(argv)
    command = to_command(args.kind, args.path, args.probe)
    if command.is_err():
        print(command.unwrap_err().code.value)
        return 1
    root = Path(args.root)
    ledger = JsonlLedger(Path(args.ledger_dir)) if args.ledger_dir else MemoryLedger()
    result = execute(
        command.unwrap(),
        FilesystemSubjectReader(root),
        DispatchRunner(),
        ledger,
        FilesystemBindingCatalog(root),
    )
    if result.is_err():
        print(result.unwrap_err().code.value)
        return 1
    receipt = result.unwrap()

    try:
        from omega_engine_woland.domain.models import WolandBoutRequestV1
        from omega_engine_woland.entrypoints.cli import generate_task_key
        from omega_engine_woland.runtime import build_woland_service
    except ImportError as error:
        return _woland_unavailable(receipt.script, f"woland import failed: {error.name}")

    try:
        findings_data = [
            {
                "probe_id": f.probe_id.value,
                "code": f.code.value,
                "path": f.path,
                "line": f.line,
            }
            for f in receipt.findings
        ]
        antibodies_data = [
            {
                "probe_id": a.probe_id.value,
                "code": a.code.value,
                "repair_class": a.repair_class.value,
                "path": a.path,
                "line": a.line,
                "authority_effect": a.authority_effect,
            }
            for a in receipt.antibodies
        ]
        task_key = generate_task_key(f"examine_{receipt.subject.path}")
        woland_request = WolandBoutRequestV1(
            objective=(
                f"Examine {receipt.subject.path} under Woland retinue.\n\n"
                f"{receipt.script}"
            ).rstrip(),
            task_key=task_key,
            carrier_context={
                "subject_path": receipt.subject.path,
                "subject_kind": receipt.subject.kind.value,
                "bout_id": receipt.bout_id.value,
                "findings": findings_data,
                "antibodies": antibodies_data,
                "evidence_receipt": receipt.script,
            },
            fixture_mode=True,
        )
        bout_service = service if service is not None else build_woland_service(repo_root=root)
        outcome = bout_service.execute_bout(woland_request)
    except (ImportError, OSError, ValueError, RuntimeError) as error:
        return _woland_unavailable(receipt.script, f"{type(error).__name__}: {error}")
    # Woland returns a typed Result: a refusal is reported, never read as a run.
    if outcome.is_err:
        refusal = outcome.unwrap_err()
        return _woland_unavailable(receipt.script, f"woland refused: {refusal.code}: {refusal.message}")
    bout_result = outcome.unwrap()

    print(receipt.script, end="")
    print(f"Woland Run: {bout_result.receipt_id}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
