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


class FileSystemPythonInventoryRepository:
    """Read Python source without following directory symlinks."""

    def _discover_python(self, target: str, excluded_directories: Sequence[str]) -> tuple[str, ...]:
        root = Path(target).resolve()
        if root.is_file():
            return (str(root),) if root.suffix == ".py" else ()
        if not root.is_dir():
            raise ValueError(f"inventory target does not exist: {target}")
        excluded = set(excluded_directories)
        discovered: list[str] = []
        for current, directories, filenames in os.walk(root, followlinks=False):
            directories[:] = sorted(
                (
                    name
                    for name in directories
                    if name not in excluded and (not (Path(current) / name).is_symlink())
                )
            )
            for filename in sorted(filenames):
                candidate = Path(current) / filename
                if candidate.suffix != ".py":
                    continue
                if candidate.is_symlink():
                    raise ValueError(f"symbolic-link Python source refused: {candidate}")
                discovered.append(str(candidate.resolve()))
        return tuple(discovered)

    def _read_text(self, path: str) -> str:
        return Path(path).read_text(encoding="utf-8")

    def discover_python(
        self, target: str, excluded_directories: Sequence[str]
    ) -> Result[tuple[str, ...], QualityInventoryExecutionError]:
        try:
            return Ok(self._discover_python(target, excluded_directories))
        except (OSError, UnicodeError, ValueError) as exc:
            return Err(QualityInventoryExecutionError(str(exc)))

    def read_text(self, path: str) -> Result[str, QualityInventoryExecutionError]:
        try:
            return Ok(self._read_text(path))
        except (OSError, UnicodeError, ValueError) as exc:
            return Err(QualityInventoryExecutionError(str(exc)))
