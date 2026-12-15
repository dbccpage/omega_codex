"""Filesystem resolution belongs at the boundary, including symlink containment."""

from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.path_resolution_error import PathResolutionError


class FilePathResolver:
    def resolve(self, root: Path, target: Path | str) -> Result[Path, PathResolutionError]:
        try:
            base = root.resolve()
            candidate = Path(target)
            resolved = (
                (base / candidate).resolve() if not candidate.is_absolute() else candidate.resolve()
            )
            if not resolved.is_relative_to(base):
                return Err(
                    PathResolutionError("PATH_ESCAPE", f"target escapes project root: {target}")
                )
            return Ok(resolved)
        except (OSError, ValueError, RuntimeError) as exc:
            return Err(PathResolutionError("PATH_RESOLUTION_FAILED", str(exc)))
