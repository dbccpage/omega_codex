"""Local filesystem primitives for bounded, link-confined trace custody."""

import os
import stat
import time
import uuid
from pathlib import Path

from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError


def guard_path(root: Path, path: Path, *, parent_required: bool = True) -> None:
    boundary = root.absolute()
    if "\x00" in str(boundary) or "\x00" in str(path):
        raise TraceError("TRACE_PATH_UNSAFE", "NUL path bytes are forbidden")
    # Retain the configured spelling until links and aliases have been checked;
    # resolve() alone would erase the evidence of a linked root.
    for ancestor in reversed((boundary, *boundary.parents)):
        info = ancestor.lstat()
        if (
            not stat.S_ISDIR(info.st_mode)
            or stat.S_ISLNK(info.st_mode)
            or getattr(info, "st_file_attributes", 0) & 0x400
        ):
            raise TraceError(
                "TRACE_PATH_UNSAFE",
                "The configured trace root has a linked or non-directory ancestor",
            )
    if boundary.resolve(strict=True) != boundary or any(
        part in (".", "..") or part.endswith((" ", ".")) for part in boundary.parts[1:]
    ):
        raise TraceError("TRACE_PATH_UNSAFE", "The configured trace root is an alias")
    if os.name == "nt" and boundary.drive.startswith("\\\\"):
        raise TraceError(
            "TRACE_PATH_UNSAFE",
            "Network trace roots are outside the supported local filesystem contract",
        )
    try:
        relative = path.absolute().relative_to(boundary)
    except ValueError as exc:
        raise TraceError("TRACE_PATH_UNSAFE", "Trace path escapes its trusted root") from exc
    if not relative.parts:
        raise TraceError("TRACE_PATH_UNSAFE", "Trace target cannot be its root")
    if any(
        part in (".", "..") or ":" in part or part.endswith((" ", ".")) for part in relative.parts
    ):
        raise TraceError(
            "TRACE_PATH_UNSAFE", "Ambiguous or parent-traversing path components are forbidden"
        )
    current = boundary
    for index, part in enumerate(relative.parts):
        current = current / part
        try:
            info = current.lstat()
        except FileNotFoundError:
            if index < len(relative.parts) - 1 and parent_required:
                raise TraceError(
                    "TRACE_EVIDENCE_LOST", f"Required trace directory is absent: {current}"
                )
            continue
        if stat.S_ISLNK(info.st_mode) or getattr(info, "st_file_attributes", 0) & 0x400:
            raise TraceError("TRACE_PATH_UNSAFE", f"Filesystem links are forbidden: {current}")
        if index < len(relative.parts) - 1 and not stat.S_ISDIR(info.st_mode):
            raise TraceError("TRACE_PATH_UNSAFE", f"Trace parent is not a directory: {current}")
        if index == len(relative.parts) - 1 and not stat.S_ISREG(info.st_mode):
            raise TraceError("TRACE_PATH_UNSAFE", f"Trace target is not a regular file: {current}")
        if index == len(relative.parts) - 1 and info.st_nlink != 1:
            raise TraceError(
                "TRACE_PATH_UNSAFE", f"Hard-linked trace target is forbidden: {current}"
            )
        if current.resolve(strict=True) != current:
            raise TraceError("TRACE_PATH_UNSAFE", f"Filesystem aliases are forbidden: {current}")


def read_bounded(root: Path, path: Path, limit: int, *, optional: bool = False) -> bytes | None:
    guard_path(root, path)
    try:
        fd = os.open(path, os.O_RDONLY | getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0))
    except FileNotFoundError:
        if optional:
            return None
        raise TraceError("TRACE_EVIDENCE_LOST", f"Required trace file is absent: {path}")
    with os.fdopen(fd, "rb") as handle:
        info = os.fstat(handle.fileno())
        if not stat.S_ISREG(info.st_mode) or info.st_nlink != 1:
            raise TraceError("TRACE_PATH_UNSAFE", "Opened trace file has unsafe identity")
        if info.st_size > limit:
            raise TraceError("TRACE_CAPACITY", f"Trace file exceeds its byte limit: {path}")
        raw = handle.read(limit + 1)
        if len(raw) > limit:
            raise TraceError("TRACE_CAPACITY", f"Trace file grew beyond its byte limit: {path}")
        return raw


def replace_bytes(root: Path, path: Path, raw: bytes) -> None:
    guard_path(root, path)
    staging = path.with_name(f".{path.name}.oeop-trace-{uuid.uuid4().hex}.tmp")
    fd = os.open(staging, os.O_CREAT | os.O_EXCL | os.O_WRONLY | getattr(os, "O_BINARY", 0), 0o600)
    try:
        with os.fdopen(fd, "wb") as handle:
            handle.write(raw)
            handle.flush()
            os.fsync(handle.fileno())
        deadline = time.monotonic() + 1.0
        while True:
            try:
                guard_path(root, path)
                os.replace(staging, path)
                break
            except PermissionError:
                if os.name != "nt" or time.monotonic() >= deadline:
                    raise
                time.sleep(0.01)
    finally:
        if staging.exists():
            staging.unlink()


def create_bytes(root: Path, path: Path, raw: bytes) -> None:
    """Create-only provisioning; an interrupted partial file requires explicit repair."""
    guard_path(root, path)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
