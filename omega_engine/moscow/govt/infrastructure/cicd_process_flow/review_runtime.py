"""Canonical path and executable adapters for exact-head PR review."""

from __future__ import annotations

import datetime
import os
import shutil
import stat
import sys
from collections.abc import Mapping
from pathlib import Path

from .review_contracts import (
    _FORBIDDEN_GIT_ENV_EXACT,
    _FORBIDDEN_GIT_ENV_PREFIXES,
    _LOWER_COMMIT_OID,
    ReviewRefusal,
)


def _repository_root() -> Path:
    return Path(__file__).resolve().parents[3]


def _utc_timestamp() -> str:
    return datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%SZ")


def _same_path(left: Path, right: Path) -> bool:
    return os.path.normcase(os.path.abspath(left)) == os.path.normcase(os.path.abspath(right))


def _inside_root(root: Path, target: Path) -> bool:
    try:
        common = os.path.commonpath((str(root), str(target)))
    except ValueError:
        return False
    return _same_path(Path(common), root)


def _is_app_exec_link(path: Path) -> bool:
    if os.name != "nt" or path.suffix.lower() != ".exe":
        return False
    try:
        import ctypes
        from ctypes import wintypes

        kernel32 = ctypes.windll.kernel32

        class WIN32_FIND_DATAW(ctypes.Structure):
            _fields_ = [
                ("dwFileAttributes", wintypes.DWORD),
                ("ftCreationTime", wintypes.FILETIME),
                ("ftLastAccessTime", wintypes.FILETIME),
                ("ftLastWriteTime", wintypes.FILETIME),
                ("nFileSizeHigh", wintypes.DWORD),
                ("nFileSizeLow", wintypes.DWORD),
                ("dwReserved0", wintypes.DWORD),
                ("dwReserved1", wintypes.DWORD),
                ("cFileName", ctypes.c_wchar * 260),
                ("cAlternateFileName", ctypes.c_wchar * 14),
            ]

        find_first = kernel32.FindFirstFileW
        find_first.argtypes = [ctypes.c_wchar_p, ctypes.POINTER(WIN32_FIND_DATAW)]
        find_first.restype = wintypes.HANDLE
        find_close = kernel32.FindClose
        find_close.argtypes = [wintypes.HANDLE]
        find_close.restype = wintypes.BOOL
        data = WIN32_FIND_DATAW()
        handle = find_first(str(path), ctypes.byref(data))
        if handle in (wintypes.HANDLE(-1).value, -1, 0xFFFFFFFFFFFFFFFF):
            return False
        find_close(handle)
        return bool(data.dwReserved0 == 0x8000001B)
    except Exception:  # noqa: BLE001 - platform metadata probe
        return False


def _path_has_reparse_attribute(path: Path) -> bool:
    if path.is_symlink():
        return True
    try:
        metadata = path.stat(follow_symlinks=False)
    except (FileNotFoundError, OSError):
        return False
    if not bool(getattr(metadata, "st_file_attributes", 0) & 0x400):
        return False
    return not _is_app_exec_link(path)


def _existing_ancestors(path: Path) -> tuple[Path, ...]:
    current = Path(os.path.abspath(path))
    ancestors: list[Path] = []
    while True:
        if current.exists() or current.is_symlink():
            ancestors.append(current)
        parent = current.parent
        if parent == current:
            break
        current = parent
    return tuple(reversed(ancestors))


def _assert_no_reparse_components(path: Path) -> None:
    for component in _existing_ancestors(path):
        if _path_has_reparse_attribute(component):
            raise ReviewRefusal(
                "REPARSE_POINT_REFUSED",
                f"symlink, junction, or reparse path component: {component}",
            )


def _canonical_existing_path(path: str | os.PathLike[str], *, label: str) -> Path:
    candidate = Path(os.path.abspath(os.fspath(path)))
    _assert_no_reparse_components(candidate)
    if os.name == "nt" and _is_app_exec_link(candidate):
        return candidate
    try:
        canonical = candidate.resolve(strict=True)
    except OSError as error:
        raise ReviewRefusal("INVALID_PATH", f"{label} cannot resolve: {error}") from error
    if not _same_path(candidate, canonical):
        raise ReviewRefusal("INVALID_PATH", f"{label} must already be canonical")
    _assert_no_reparse_components(canonical)
    return canonical


def _require_commit_oid(value: object, *, field: str) -> str:
    if not isinstance(value, str) or _LOWER_COMMIT_OID.fullmatch(value) is None:
        raise ReviewRefusal(
            "INVALID_GIT_OID", f"{field} must be a full lowercase commit OID"
        )
    return value


def _refuse_git_environment_overrides(environment: Mapping[str, str]) -> None:
    offenders = []
    for key in environment:
        upper = key.upper()
        if upper in _FORBIDDEN_GIT_ENV_EXACT or any(
            upper.startswith(prefix) for prefix in _FORBIDDEN_GIT_ENV_PREFIXES
        ):
            offenders.append(key)
    if offenders:
        raise ReviewRefusal(
            "GIT_ENVIRONMENT_OVERRIDE",
            "ambient Git repository/config/object overrides refused: "
            + ", ".join(sorted(offenders, key=str.casefold)),
        )


def _resolve_host_executable(
    executable: str | os.PathLike[str],
    *,
    repository: Path,
    search_path: bool,
    label: str,
) -> Path:
    requested = os.fspath(executable)
    located = shutil.which(requested) if search_path else requested
    if not located:
        raise ReviewRefusal("EXECUTABLE_UNAVAILABLE", f"{label} is unavailable")
    candidate = _canonical_existing_path(located, label=label)
    if not candidate.is_file() or not stat.S_ISREG(candidate.stat().st_mode):
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} is not a regular file")
    if _inside_root(repository, candidate):
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} must be outside the audited worktree")
    if os.name == "nt":
        _validate_windows_executable(candidate, label=label)
    elif not os.access(candidate, os.X_OK):
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} is not executable")
    return candidate


def _validate_windows_executable(candidate: Path, *, label: str) -> None:
    if candidate.suffix.lower() != ".exe":
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} is not an .exe")
    if _is_app_exec_link(candidate):
        return
    try:
        with candidate.open("rb") as stream:
            header = stream.read(64)
            _validate_dos_header(header, candidate=candidate, label=label)
            stream.seek(int.from_bytes(header[60:64], "little"))
            signature = stream.read(4)
    except OSError as error:
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} cannot be read: {error}") from error
    if signature != b"PE\0\0":
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} lacks a PE signature")


def _validate_dos_header(header: bytes, *, candidate: Path, label: str) -> None:
    if len(header) < 64 or header[:2] != b"MZ":
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} lacks a DOS header")
    pe_offset = int.from_bytes(header[60:64], "little")
    if pe_offset < 64 or pe_offset > candidate.stat().st_size - 4:
        raise ReviewRefusal("INVALID_EXECUTABLE", f"{label} has an invalid PE offset")


def resolve_pinned_interpreter(
    repository: str | os.PathLike[str],
    executable: str | os.PathLike[str] | None = None,
) -> Path:
    root = _canonical_existing_path(repository, label="audited repository")
    requested = executable if executable is not None else sys.executable
    if not Path(os.fspath(requested)).is_absolute():
        raise ReviewRefusal("INVALID_EXECUTABLE", "sys.executable must be absolute")
    return _resolve_host_executable(
        requested, repository=root, search_path=False, label="sys.executable"
    )


def resolve_local_ci_runner(repository: str | os.PathLike[str]) -> Path:
    root = _canonical_existing_path(repository, label="trusted reviewer repository")
    expected = root / "omega_engine_operations" / "entrypoints" / "local_ci.py"
    runner = _canonical_existing_path(expected, label="canonical local_ci.py")
    if runner != expected or not runner.is_file() or not stat.S_ISREG(runner.stat().st_mode):
        raise ReviewRefusal(
            "LOCAL_CI_ENTRYPOINT_REFUSED",
            "canonical omega_engine_operations/entrypoints/local_ci.py is required",
        )
    return runner
