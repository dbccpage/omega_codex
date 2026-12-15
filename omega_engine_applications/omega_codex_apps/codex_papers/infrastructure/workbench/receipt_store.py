"""JSON receipt and JSONL trace adapter for workbench demo runs.

AuthorityEffect: None.
"""

from __future__ import annotations

import json
from pathlib import Path

from omega_engine_applications.omega_codex_apps.codex_papers.domain.workbench.models import DemoRun


class FilesystemReceiptStore:
    """Write and reread demo receipts on the local filesystem."""

    def write_run(self, run: DemoRun, output_dir: Path) -> tuple[Path, Path]:
        output_dir.mkdir(parents=True, exist_ok=True)
        receipt_path = output_dir / "omega_dda_demo_receipt.json"
        trace_path = output_dir / "omega_dda_demo_trace.jsonl"
        with receipt_path.open("w", encoding="utf-8", newline="\n") as handle:
            json.dump(run.to_dict(), handle, indent=2, sort_keys=True)
            handle.write("\n")
        with trace_path.open("w", encoding="utf-8", newline="\n") as handle:
            for record in run.trace_records():
                handle.write(json.dumps(record, sort_keys=True))
                handle.write("\n")
        return receipt_path, trace_path

    def read_replay(self, path: Path) -> object:
        with path.open("r", encoding="utf-8") as handle:
            text = handle.read()
        if path.suffix.lower() == ".jsonl":
            return [json.loads(line) for line in text.splitlines() if line.strip()]
        return json.loads(text)


__all__ = ["FilesystemReceiptStore"]
