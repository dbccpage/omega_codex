from __future__ import annotations
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityInventoryExecutionError,
)
import json
import os
import subprocess
import sys
from pathlib import Path
from typing import Sequence


class RuffComplexityAnalyzer:
    """Run Ruff's canonical C901 implementation as an injected adapter."""

    def _c901_findings(self, target: str, maximum: int) -> tuple[tuple[str, int, str], ...]:
        completed = subprocess.run(
            (
                sys.executable,
                "-m",
                "ruff",
                "check",
                "--isolated",
                "--select",
                "C901",
                "--output-format",
                "json",
                "--config",
                f"lint.mccabe.max-complexity={maximum}",
                target,
            ),
            check=False,
            capture_output=True,
            text=True,
            timeout=600,
        )
        if completed.returncode not in (0, 1):
            detail = completed.stderr.strip() or completed.stdout.strip()
            raise ValueError(f"Ruff C901 execution failed ({completed.returncode}): {detail}")
        try:
            payload = json.loads(completed.stdout or "[]")
        except json.JSONDecodeError as exc:
            raise ValueError(f"Ruff emitted invalid JSON: {exc}") from exc
        findings: list[tuple[str, int, str]] = []
        for item in payload:
            findings.append(
                (
                    str(Path(item["filename"]).resolve()),
                    int(item["location"]["row"]),
                    str(item["message"]),
                )
            )
        return tuple(findings)

    def c901_findings(
        self, target: str, maximum: int
    ) -> Result[tuple[tuple[str, int, str], ...], QualityInventoryExecutionError]:
        try:
            return Ok(self._c901_findings(target, maximum))
        except (OSError, UnicodeError, ValueError, subprocess.TimeoutExpired) as exc:
            return Err(QualityInventoryExecutionError(str(exc)))
