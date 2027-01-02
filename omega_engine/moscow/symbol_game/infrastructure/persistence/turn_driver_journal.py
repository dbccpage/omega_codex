"""Turn Driver Journal implementation. AuthorityEffect: None."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from omega_engine_operations.domain.rop.result import Err, Ok, Refusal, Result


class FileTurnDriverJournal:
    """Safely appends turn execution rows to JSON-L files with fail-closed error handling."""

    def __init__(self, trace_dir: Path) -> None:
        self._trace_dir = trace_dir
        self._ddc_trace_path = trace_dir / "ddc_trace.jsonl"
        self._cemetery_path = trace_dir / "cemetery.jsonl"

    @property
    def ddc_trace_path(self) -> Path:
        return self._ddc_trace_path

    @property
    def cemetery_path(self) -> Path:
        return self._cemetery_path

    def record_step(self, row: dict[str, Any]) -> Result[None, Refusal]:
        """Safely append an accepted step row to ddc_trace.jsonl."""
        try:
            self._trace_dir.mkdir(parents=True, exist_ok=True)
            with open(self._ddc_trace_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(row, sort_keys=True) + "\n")
            return Ok(None)
        except OSError as e:
            return Err(
                Refusal(
                    code="INFRASTRUCTURE_FAILURE",
                    message=f"Failed to record step to {self._ddc_trace_path}: {e}",
                    locus="turn_driver_journal",
                )
            )

    def record_cemetery(self, row: dict[str, Any]) -> Result[None, Refusal]:
        """Safely append a refused or quarantined candidate row to cemetery.jsonl."""
        try:
            self._trace_dir.mkdir(parents=True, exist_ok=True)
            with open(self._cemetery_path, "a", encoding="utf-8") as f:
                f.write(json.dumps(row, sort_keys=True) + "\n")
            return Ok(None)
        except OSError as e:
            return Err(
                Refusal(
                    code="INFRASTRUCTURE_FAILURE",
                    message=f"Failed to record cemetery entry to {self._cemetery_path}: {e}",
                    locus="turn_driver_journal",
                )
            )
