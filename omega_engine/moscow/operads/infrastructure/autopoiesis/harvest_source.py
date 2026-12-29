"""Filesystem acquisition and verified clearing for autopoietic harvest."""

from __future__ import annotations

import hashlib
import os
import stat
from pathlib import Path
from typing import Mapping

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.autopoiesis.autopoiesis_error import AutopoiesisError
from omega_engine.moscow.operads.domain.autopoiesis.ports import ArtifactLocation, HarvestSourceFile


class FilesystemHarvestSource:
    @staticmethod
    def _root(source: ArtifactLocation | str) -> Path:
        root = Path(source).absolute()
        for parent in [*reversed(root.parents), root]:
            info = parent.lstat()
            if (
                not stat.S_ISDIR(info.st_mode)
                or getattr(info, "st_file_attributes", 0) & 0x400
                or parent.resolve() != parent
            ):
                raise AutopoiesisError(
                    "PRE_CLEAN_REFUSAL", f"Linked or non-directory source: {parent}"
                )
        return root

    def resolve(self, source: ArtifactLocation | str) -> Result[str, AutopoiesisError]:
        try:
            return Ok(str(self._root(source)))
        except AutopoiesisError as error:
            return Err(error)
        except OSError as error:
            return Err(AutopoiesisError("HARVEST_SOURCE_UNAVAILABLE", str(error)))

    @staticmethod
    def _inventory(root: Path) -> list[Path]:
        def fail(error: OSError) -> None:
            raise error

        files = []
        for parent, directories, names in os.walk(root, followlinks=False, onerror=fail):
            for name in [*directories, *names]:
                path = Path(parent) / name
                info = path.lstat()
                if getattr(info, "st_file_attributes", 0) & 0x400 or stat.S_ISLNK(info.st_mode):
                    raise AutopoiesisError("PRE_CLEAN_REFUSAL", f"Linked source entry: {path}")
                if name in names:
                    if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
                        raise AutopoiesisError(
                            "PRE_CLEAN_REFUSAL", f"Non-regular or aliased source: {path}"
                        )
                    files.append(path)
        return sorted(files, key=lambda path: path.relative_to(root).as_posix().encode("utf-8"))

    @staticmethod
    def _bytes(path: Path) -> bytes:
        before = path.lstat()
        if (
            not stat.S_ISREG(before.st_mode)
            or before.st_nlink != 1
            or getattr(before, "st_file_attributes", 0) & 0x400
        ):
            raise AutopoiesisError("PRE_CLEAN_REFUSAL", f"Non-regular or aliased source: {path}")
        with path.open("rb") as stream:
            opened = os.fstat(stream.fileno())
            if (opened.st_dev, opened.st_ino) != (before.st_dev, before.st_ino):
                raise AutopoiesisError("PRE_CLEAN_REFUSAL", f"Source changed during open: {path}")
            content = stream.read()
            after = os.fstat(stream.fileno())
        if (opened.st_size, opened.st_mtime_ns) != (after.st_size, after.st_mtime_ns):
            raise AutopoiesisError("PRE_CLEAN_REFUSAL", f"Source changed during read: {path}")
        return content

    def read_directory(self, root: str) -> Result[tuple[HarvestSourceFile, ...], AutopoiesisError]:
        try:
            directory = self._root(root)
            return Ok(
                tuple(
                    HarvestSourceFile(
                        relative_path=path.relative_to(directory).as_posix(),
                        file_type=path.suffix.lstrip(".").lower() or "txt",
                        content=self._bytes(path),
                    )
                    for path in self._inventory(directory)
                )
            )
        except AutopoiesisError as error:
            return Err(error)
        except OSError as error:
            return Err(AutopoiesisError("HARVEST_SOURCE_READ_FAILED", str(error)))

    def clear_verified(
        self, root: str, expected: Mapping[str, str]
    ) -> Result[int, AutopoiesisError]:
        removed: list[str] = []
        directories_removed: list[str] = []
        try:
            directory = self._root(root)
            paths = self._inventory(directory)
            observed = {
                path.relative_to(directory).as_posix(): hashlib.sha256(
                    self._bytes(path)
                ).hexdigest()
                for path in paths
            }
            if observed != expected:
                raise AutopoiesisError("PRE_CLEAN_REFUSAL", "Source changed after verification")
            count = len([path for path in directory.iterdir() if path.name != ".gitkeep"])
            for path in paths:
                if path == directory / ".gitkeep":
                    continue
                relative = path.relative_to(directory).as_posix()
                if hashlib.sha256(self._bytes(path)).hexdigest() != expected[relative]:
                    raise AutopoiesisError("PRE_CLEAN_REFUSAL", "Source changed before removal")
                path.unlink()
                removed.append(relative)
            for parent, _, _ in os.walk(directory, topdown=False, followlinks=False):
                if Path(parent) != directory:
                    Path(parent).rmdir()
                    directories_removed.append(Path(parent).relative_to(directory).as_posix())
            gitkeep = directory / ".gitkeep"
            if not gitkeep.exists():
                with gitkeep.open("x", encoding="utf-8") as stream:
                    stream.write("# Autopoietic Harvest Managed\n")
            return Ok(count)
        except AutopoiesisError as error:
            return Err(
                error.with_partial(removed_files=removed, removed_directories=directories_removed)
            )
        except OSError as error:
            return Err(
                AutopoiesisError(
                    "HARVEST_CLEAR_INCOMPLETE",
                    str(error),
                    partial={"removed_files": removed, "removed_directories": directories_removed},
                )
            )
