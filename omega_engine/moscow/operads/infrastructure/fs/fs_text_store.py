"""Confined, atomic text storage for explicit governance repairs."""

from pathlib import Path
import os
import stat
import tempfile

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.governance_digest.governance_storage_error import GovernanceStorageError
from ...domain.ddc_execution.trace_contract import is_trace_runtime_name


class FsTextStore:
    def __init__(self, workspace: Path) -> None:
        self._root = workspace.absolute()

    def _path(self, relative: str, *, create_parents: bool = False) -> Path:
        if type(relative) is not str or not relative or any(char in relative for char in "\\:\0"):
            raise GovernanceStorageError(
                "GOVERNANCE_PATH_INVALID", "Expected a relative POSIX path", path=str(relative)
            )
        parts = relative.split("/")
        if any(
            part in ("", ".", "..") or part.endswith((" ", ".")) for part in parts
        ) or is_trace_runtime_name(parts[-1]):
            raise GovernanceStorageError(
                "GOVERNANCE_PATH_INVALID", "Ambiguous or reserved runtime path", path=relative
            )
        path = self._root.joinpath(*parts)
        for ancestor in reversed((path.parent, *path.parent.parents)):
            try:
                info = ancestor.lstat()
            except FileNotFoundError:
                if create_parents and ancestor.is_relative_to(self._root):
                    ancestor.mkdir()
                    info = ancestor.lstat()
                else:
                    continue
            if (
                not stat.S_ISDIR(info.st_mode)
                or stat.S_ISLNK(info.st_mode)
                or getattr(info, "st_file_attributes", 0) & 0x400
                or ancestor.resolve() != ancestor
            ):
                raise GovernanceStorageError(
                    "GOVERNANCE_PATH_UNSAFE", "Linked or aliased parent", path=relative
                )
        try:
            info = path.lstat()
        except FileNotFoundError:
            return path
        if (
            not stat.S_ISREG(info.st_mode)
            or info.st_nlink != 1
            or getattr(info, "st_file_attributes", 0) & 0x400
            or path.resolve() != path
        ):
            raise GovernanceStorageError(
                "GOVERNANCE_PATH_UNSAFE", "Nonregular, linked, or aliased target", path=relative
            )
        return path

    def read(self, relative_path: str) -> Result[str | None, GovernanceStorageError]:
        try:
            path = self._path(relative_path)
            try:
                with path.open("r", encoding="utf-8", newline="") as handle:
                    return Ok(handle.read())
            except FileNotFoundError:
                return Ok(None)
        except GovernanceStorageError as error:
            return Err(error)
        except (OSError, UnicodeError) as error:
            return Err(
                GovernanceStorageError("GOVERNANCE_READ_FAILED", str(error), path=relative_path)
            )

    def write(self, relative_path: str, text: str) -> Result[None, GovernanceStorageError]:
        if type(text) is not str:
            return Err(
                GovernanceStorageError(
                    "GOVERNANCE_TEXT_INVALID", "Expected text", path=relative_path
                )
            )
        temporary = None
        applied = False
        try:
            path = self._path(relative_path, create_parents=True)
            with tempfile.NamedTemporaryFile(dir=path.parent, delete=False) as handle:
                temporary = Path(handle.name)
                handle.write(text.encode("utf-8"))
                handle.flush()
                os.fsync(handle.fileno())
            self._path(relative_path)
            os.replace(temporary, path)
            applied = True
            temporary = None
            return Ok(None)
        except GovernanceStorageError as error:
            return Err(error)
        except (OSError, UnicodeError) as error:
            return Err(
                GovernanceStorageError(
                    "GOVERNANCE_WRITE_FAILED", str(error), path=relative_path, applied=applied
                )
            )
        finally:
            if temporary is not None:
                try:
                    temporary.unlink(missing_ok=True)
                except OSError:
                    # The original failure is retained; abandoned temporary
                    # bytes are never considered an applied governance edit.
                    pass
