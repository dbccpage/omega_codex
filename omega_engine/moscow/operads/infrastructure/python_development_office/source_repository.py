"""Filesystem implementation of the Python Development Office source port."""

from __future__ import annotations

from pathlib import Path
from typing import Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.errors import (
    SourceReadError,
)


class FileSystemSourceRepository:
    def current_directory(self) -> Result[str, SourceReadError]:
        try:
            return Ok(str(Path.cwd()))
        except OSError as error:
            return Err(SourceReadError(".", str(error)))

    def resolve_path(self, path: str, project_root: str) -> Result[str, SourceReadError]:
        try:
            source_path = Path(path)
            if not source_path.is_absolute():
                source_path = Path(project_root) / source_path
            return Ok(str(source_path.resolve()))
        except (OSError, ValueError) as error:
            return Err(SourceReadError(path, str(error)))

    def discover(
        self, targets: Sequence[str], project_root: str
    ) -> Result[tuple[str, ...], SourceReadError]:
        try:
            return self._discover(targets, project_root)
        except (OSError, ValueError) as error:
            return Err(SourceReadError(project_root, str(error)))

    def _discover(
        self, targets: Sequence[str], project_root: str
    ) -> Result[tuple[str, ...], SourceReadError]:
        discovered: set[str] = set()
        for target in targets:
            resolved = self.resolve_path(target, project_root)
            if resolved.is_err:
                return resolved
            path = Path(resolved.value)
            if path.is_file() and path.suffix == ".py":
                discovered.add(str(path))
            elif path.is_dir():
                discovered.update(
                    str(file.resolve()) for file in path.rglob("*.py") if file.is_file()
                )
        return Ok(tuple(sorted(discovered)))

    def read_source(self, path: str) -> Result[str, SourceReadError]:
        try:
            return Ok(Path(path).read_text(encoding="utf-8"))
        except (OSError, UnicodeDecodeError) as exc:
            return Err(SourceReadError(path, str(exc)))
