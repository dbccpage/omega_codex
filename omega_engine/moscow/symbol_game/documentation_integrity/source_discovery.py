"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import os
import re
from concurrent.futures import ThreadPoolExecutor, as_completed
from pathlib import Path
from typing import Any, Iterable

from .domain import (
    SHA256_CHUNK_SIZE,
    IntegrityError,
    absolute_repo_path,
    is_control_artifact,
    source_root_paths,
)
from .git_adapter import git

# ==============================================================================
# Source Discovery & Hashing Constants (review table: DISCOVERY_CONSTANTS)
# ==============================================================================

CMD_STATUS = "status"
FLAG_PORCELAIN_V1 = "--porcelain=v1"
FLAG_NUL_TERMINATED = "-z"
FLAG_UNTRACKED_FILES_ALL = "--untracked-files=all"
FLAG_IGNORED = "--ignored"
FLAG_SEPARATOR = "--"

STATUS_IGNORED_PREFIX = "!!"
STATUS_UNTRACKED_PREFIX = "??"
STATUS_RENAME = "R"
STATUS_COPY = "C"

STATE_IGNORED = "ignored"
STATE_UNTRACKED = "untracked"
STATE_TRACKED_MODIFIED = "tracked_modified"

ENCODING_ASCII = "ascii"
ENCODING_UTF8 = "utf-8"
ERROR_STRATEGY_REPLACE = "replace"
ERROR_STRATEGY_SURROGATEESCAPE = "surrogateescape"

BYTE_NUL = b"\0"
CHAR_SLASH = "/"
BACKSLASH = "\\"

REGEX_INACCESSIBLE_DIR = r"could not open directory '([^']+)'"

DEFAULT_MIN_WORKERS = 4
DEFAULT_MAX_WORKERS = 32
WORKER_MULTIPLIER = 2

DISCOVERY_CONSTANTS: dict[str, Any] = {
    "cmd_status": CMD_STATUS,
    "flag_porcelain_v1": FLAG_PORCELAIN_V1,
    "flag_nul_terminated": FLAG_NUL_TERMINATED,
    "flag_untracked_files_all": FLAG_UNTRACKED_FILES_ALL,
    "flag_ignored": FLAG_IGNORED,
    "flag_separator": FLAG_SEPARATOR,
    "status_ignored_prefix": STATUS_IGNORED_PREFIX,
    "status_untracked_prefix": STATUS_UNTRACKED_PREFIX,
    "status_rename": STATUS_RENAME,
    "status_copy": STATUS_COPY,
    "state_ignored": STATE_IGNORED,
    "state_untracked": STATE_UNTRACKED,
    "state_tracked_modified": STATE_TRACKED_MODIFIED,
    "encoding_ascii": ENCODING_ASCII,
    "encoding_utf8": ENCODING_UTF8,
    "error_strategy_replace": ERROR_STRATEGY_REPLACE,
    "error_strategy_surrogateescape": ERROR_STRATEGY_SURROGATEESCAPE,
    "regex_inaccessible_dir": REGEX_INACCESSIBLE_DIR,
    "default_min_workers": DEFAULT_MIN_WORKERS,
    "default_max_workers": DEFAULT_MAX_WORKERS,
    "worker_multiplier": WORKER_MULTIPLIER,
}


# ==============================================================================
# Source Discovery Class
# ==============================================================================


class SourceDiscovery:
    """Discovers worktree files and hashes immutable read snapshots."""

    def sha256_file_with_size(self, path: Path) -> tuple[str, int]:
        """Hash an immutable read snapshot and return its observed byte length in a single pass."""
        digest = hashlib.sha256()
        total_bytes = 0
        with path.open("rb") as handle:
            while chunk := handle.read(SHA256_CHUNK_SIZE):
                digest.update(chunk)
                total_bytes += len(chunk)
        return digest.hexdigest(), total_bytes

    def sha256_file(self, path: Path) -> str:
        digest, _ = self.sha256_file_with_size(path)
        return digest

    def hash_stable_paths(
        self, repo_root: Path, paths: Iterable[str]
    ) -> dict[str, tuple[str | None, int | None]]:
        """Hash the large evidence corpus concurrently without weakening the lock.

        The raw archive has many small files; serial file-open overhead dominates its
        validation time on Windows. Hashing independent files in a bounded pool
        keeps the same SHA-256 evidence while making the foundation check practical.
        """
        values = list(paths)
        if not values:
            return {}
        workers = min(
            DEFAULT_MAX_WORKERS,
            max(DEFAULT_MIN_WORKERS, (os.cpu_count() or DEFAULT_MIN_WORKERS) * WORKER_MULTIPLIER),
        )
        results: dict[str, tuple[str | None, int | None]] = {}
        with ThreadPoolExecutor(max_workers=workers) as executor:
            future_paths = {
                executor.submit(
                    self.sha256_file_with_size, absolute_repo_path(repo_root, source_path)
                ): source_path
                for source_path in values
            }
            for future in as_completed(future_paths):
                source_path = future_paths[future]
                try:
                    results[source_path] = future.result()
                except OSError:
                    results[source_path] = (None, None)
        return results

    def _porcelain_entries(
        self, records: list[bytes], roots: list[str], contract: dict[str, Any], repo_root: Path
    ) -> tuple[dict[str, str], dict[str, str]]:
        files: dict[str, str] = {}
        directories: dict[str, str] = {}
        index = 0
        while index < len(records):
            record = records[index]
            index += 1
            if len(record) < 4:
                continue
            state = record[:2].decode(ENCODING_ASCII, errors=ERROR_STRATEGY_REPLACE)
            source_path = record[3:].decode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE)
            if STATUS_RENAME in state or STATUS_COPY in state:
                index += 1
            if not any(source_path == root or source_path.startswith(root + CHAR_SLASH) for root in roots):
                continue
            if is_control_artifact(contract, source_path):
                continue
            git_state = (
                STATE_IGNORED
                if state == STATUS_IGNORED_PREFIX
                else STATE_UNTRACKED
                if state == STATUS_UNTRACKED_PREFIX
                else STATE_TRACKED_MODIFIED
            )
            target = directories if absolute_repo_path(repo_root, source_path).is_dir() else files
            target[source_path.rstrip(CHAR_SLASH) + CHAR_SLASH if target is directories else source_path] = git_state
        return files, directories

    def _inaccessible_paths(self, stderr: bytes, roots: list[str]) -> set[str]:
        inaccessible: set[str] = set()
        for match in re.finditer(
            REGEX_INACCESSIBLE_DIR, stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE)
        ):
            candidate = match.group(1).replace(BACKSLASH, CHAR_SLASH).rstrip(CHAR_SLASH)
            if any(candidate == root or candidate.startswith(root + CHAR_SLASH) for root in roots):
                inaccessible.add(candidate + CHAR_SLASH)
        return inaccessible

    def git_discovered_paths(
        self, repo_root: Path, contract: dict[str, Any]
    ) -> tuple[dict[str, str], dict[str, str], set[str]]:
        """Discover untracked and ignored material through Git's fast path walker.

        A Python ``os.walk`` of this estate is disproportionately expensive because
        archive rewrites and Python caches contain tens of thousands of small files.
        Git already owns an optimized worktree walker and is also the authority for
        ignored status, so use its porcelain output as the discovery record. The
        returned directory entries preserve ignored cache directories without
        needlessly reading their payloads.
        """
        roots = source_root_paths(contract)
        result = git(
            repo_root,
            [CMD_STATUS, FLAG_PORCELAIN_V1, FLAG_NUL_TERMINATED, FLAG_UNTRACKED_FILES_ALL, FLAG_IGNORED, FLAG_SEPARATOR, *roots],
        )
        if result.returncode:
            raise IntegrityError(result.stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE).strip())
        records = [record for record in result.stdout.split(BYTE_NUL) if record]
        files, directories = self._porcelain_entries(records, roots, contract, repo_root)
        return files, directories, self._inaccessible_paths(result.stderr, roots)


_DEFAULT_SOURCE_DISCOVERY = SourceDiscovery()


def sha256_file(path: Path) -> str:
    return _DEFAULT_SOURCE_DISCOVERY.sha256_file(path)


def sha256_file_with_size(path: Path) -> tuple[str, int]:
    """Hash an immutable read snapshot and return its observed byte length."""
    return _DEFAULT_SOURCE_DISCOVERY.sha256_file_with_size(path)


def hash_stable_paths(
    repo_root: Path, paths: Iterable[str]
) -> dict[str, tuple[str | None, int | None]]:
    """Hash the large evidence corpus concurrently without weakening the lock."""
    return _DEFAULT_SOURCE_DISCOVERY.hash_stable_paths(repo_root, paths)


def git_discovered_paths(
    repo_root: Path, contract: dict[str, Any]
) -> tuple[dict[str, str], dict[str, str], set[str]]:
    """Discover untracked and ignored material through Git's fast path walker."""
    return _DEFAULT_SOURCE_DISCOVERY.git_discovered_paths(repo_root, contract)
