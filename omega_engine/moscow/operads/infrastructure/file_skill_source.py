"""Filesystem implementation of skill source reads and discovery."""

from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.skill_source_error import SkillSourceError


class FileSkillSource:
    def read_text(self, path: Path, encoding: str = "utf-8") -> Result[str, SkillSourceError]:
        try:
            return Ok(path.read_text(encoding=encoding))
        except (OSError, UnicodeError) as error:
            return Err(SkillSourceError("SKILL_SOURCE_UNREADABLE", str(error)))

    def discover(
        self, root: Path, pattern: str = "SKILL.md", *, recursive: bool = True
    ) -> Result[tuple[Path, ...], SkillSourceError]:
        try:
            if not root.is_dir():
                return Err(SkillSourceError("SKILL_DIRECTORY_UNAVAILABLE", str(root)))
            paths = root.rglob(pattern) if recursive else root.glob(pattern)
            return Ok(tuple(sorted(paths, key=lambda path: path.as_posix().encode("utf-8"))))
        except OSError as error:
            return Err(SkillSourceError("SKILL_DIRECTORY_UNAVAILABLE", str(error)))
