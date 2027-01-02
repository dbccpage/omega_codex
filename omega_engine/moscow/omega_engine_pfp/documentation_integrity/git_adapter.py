"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import subprocess
from pathlib import Path
from typing import Any, Iterable

from .domain import IntegrityError, source_root_paths

# ==============================================================================
# Git Adapter Constants (review table: GIT_CONSTANTS)
# ==============================================================================

GIT_EXECUTABLE = "git"

# Git subcommands and arguments
CMD_LS_FILES = "ls-files"
CMD_DIFF = "diff"
CMD_CHECK_IGNORE = "check-ignore"
CMD_REV_PARSE = "rev-parse"
CMD_SHOW = "show"

FLAG_NUL_TERMINATED = "-z"
FLAG_STAGE = "-s"
FLAG_NAME_ONLY = "--name-only"
FLAG_CACHED = "--cached"
FLAG_DIFF_FILTER_ACMRD = "--diff-filter=ACMRD"
FLAG_STDIN = "--stdin"
FLAG_SEPARATOR = "--"

REF_HEAD = "HEAD"
DIFF_RANGE_OPERATOR = "..."
REVISION_PATH_SEPARATOR = ":"

# Encodings and error strategies
ENCODING_UTF8 = "utf-8"
ENCODING_ASCII = "ascii"
ERROR_STRATEGY_REPLACE = "replace"
ERROR_STRATEGY_SURROGATEESCAPE = "surrogateescape"

BYTE_NUL = b"\0"
BYTE_TAB = b"\t"
STR_NUL = "\0"
STR_SPACE = " "

ERR_GIT_COMMAND_FAILED = "git {command} failed: {detail}"

GIT_CONSTANTS: dict[str, Any] = {
    "git_executable": GIT_EXECUTABLE,
    "cmd_ls_files": CMD_LS_FILES,
    "cmd_diff": CMD_DIFF,
    "cmd_check_ignore": CMD_CHECK_IGNORE,
    "cmd_rev_parse": CMD_REV_PARSE,
    "cmd_show": CMD_SHOW,
    "flag_nul_terminated": FLAG_NUL_TERMINATED,
    "flag_stage": FLAG_STAGE,
    "flag_name_only": FLAG_NAME_ONLY,
    "flag_cached": FLAG_CACHED,
    "flag_diff_filter_acmrd": FLAG_DIFF_FILTER_ACMRD,
    "flag_stdin": FLAG_STDIN,
    "flag_separator": FLAG_SEPARATOR,
    "ref_head": REF_HEAD,
    "diff_range_operator": DIFF_RANGE_OPERATOR,
    "revision_path_separator": REVISION_PATH_SEPARATOR,
    "encoding_utf8": ENCODING_UTF8,
    "encoding_ascii": ENCODING_ASCII,
    "error_strategy_replace": ERROR_STRATEGY_REPLACE,
    "error_strategy_surrogateescape": ERROR_STRATEGY_SURROGATEESCAPE,
    "err_git_command_failed": ERR_GIT_COMMAND_FAILED,
}


# ---------------------------------------------------------------------------
# Git Adapter Class
# ---------------------------------------------------------------------------


class GitAdapter:
    """Low-level Git command execution and output parsing adapter."""

    def git(
        self, repo_root: Path, arguments: list[str], *, input_bytes: bytes | None = None
    ) -> subprocess.CompletedProcess[bytes]:
        return subprocess.run(
            [GIT_EXECUTABLE, *arguments],
            cwd=repo_root,
            input=input_bytes,
            stdout=subprocess.PIPE,
            stderr=subprocess.PIPE,
            check=False,
        )

    def git_text(self, repo_root: Path, arguments: list[str]) -> str:
        result = self.git(repo_root, arguments)
        if result.returncode:
            detail = result.stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE).strip()
            raise IntegrityError(
                ERR_GIT_COMMAND_FAILED.format(command=STR_SPACE.join(arguments), detail=detail)
            )
        return result.stdout.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE).strip()

    def git_nul_paths(self, repo_root: Path, arguments: list[str]) -> set[str]:
        result = self.git(repo_root, arguments)
        if result.returncode not in (0, 1):
            detail = result.stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE).strip()
            raise IntegrityError(
                ERR_GIT_COMMAND_FAILED.format(command=STR_SPACE.join(arguments), detail=detail)
            )
        return {
            item.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE)
            for item in result.stdout.split(BYTE_NUL)
            if item
        }

    def git_tracked_paths(self, repo_root: Path, contract: dict[str, Any]) -> set[str]:
        return self.git_nul_paths(
            repo_root, [CMD_LS_FILES, FLAG_NUL_TERMINATED, FLAG_SEPARATOR, *source_root_paths(contract)]
        )

    def git_index_blobs(self, repo_root: Path, contract: dict[str, Any]) -> dict[str, str]:
        result = self.git(
            repo_root,
            [CMD_LS_FILES, FLAG_STAGE, FLAG_NUL_TERMINATED, FLAG_SEPARATOR, *source_root_paths(contract)],
        )
        if result.returncode:
            raise IntegrityError(
                result.stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE).strip()
            )
        blobs: dict[str, str] = {}
        for record in result.stdout.split(BYTE_NUL):
            if not record or BYTE_TAB not in record:
                continue
            prefix, raw_path = record.split(BYTE_TAB, 1)
            parts = prefix.decode(ENCODING_ASCII, errors=ERROR_STRATEGY_REPLACE).split()
            if len(parts) >= 2:
                blobs[raw_path.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE)] = parts[1]
        return blobs

    def git_modified_paths(self, repo_root: Path, contract: dict[str, Any]) -> set[str]:
        roots = source_root_paths(contract)
        unstaged = self.git_nul_paths(
            repo_root, [CMD_DIFF, FLAG_NAME_ONLY, FLAG_NUL_TERMINATED, FLAG_SEPARATOR, *roots]
        )
        staged = self.git_nul_paths(
            repo_root, [CMD_DIFF, FLAG_CACHED, FLAG_NAME_ONLY, FLAG_NUL_TERMINATED, FLAG_SEPARATOR, *roots]
        )
        return unstaged | staged

    def git_ignored_paths(self, repo_root: Path, candidates: Iterable[str]) -> set[str]:
        values = sorted(set(candidates))
        if not values:
            return set()
        payload = (
            STR_NUL.join(values).encode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE)
            + BYTE_NUL
        )
        result = self.git(
            repo_root, [CMD_CHECK_IGNORE, FLAG_NUL_TERMINATED, FLAG_STDIN], input_bytes=payload
        )
        if result.returncode not in (0, 1):
            raise IntegrityError(
                result.stderr.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE).strip()
            )
        return {
            item.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_SURROGATEESCAPE)
            for item in result.stdout.split(BYTE_NUL)
            if item
        }

    def git_revision(self, repo_root: Path) -> str:
        return self.git_text(repo_root, [CMD_REV_PARSE, REF_HEAD])

    def git_changed_paths(self, repo_root: Path, base: str) -> set[str]:
        return self.git_nul_paths(
            repo_root,
            [
                CMD_DIFF,
                FLAG_NAME_ONLY,
                FLAG_DIFF_FILTER_ACMRD,
                FLAG_NUL_TERMINATED,
                f"{base}{DIFF_RANGE_OPERATOR}{REF_HEAD}",
            ],
        )

    def git_show(self, repo_root: Path, revision: str, relative_path: str) -> str | None:
        result = self.git(repo_root, [CMD_SHOW, f"{revision}{REVISION_PATH_SEPARATOR}{relative_path}"])
        if result.returncode:
            return None
        return result.stdout.decode(ENCODING_UTF8, errors=ERROR_STRATEGY_REPLACE)


# ---------------------------------------------------------------------------
# Module-level convenience functions
# ---------------------------------------------------------------------------

_DEFAULT_GIT_ADAPTER = GitAdapter()


def git(
    repo_root: Path, arguments: list[str], *, input_bytes: bytes | None = None
) -> subprocess.CompletedProcess[bytes]:
    return _DEFAULT_GIT_ADAPTER.git(repo_root, arguments, input_bytes=input_bytes)


def git_text(repo_root: Path, arguments: list[str]) -> str:
    return _DEFAULT_GIT_ADAPTER.git_text(repo_root, arguments)


def git_nul_paths(repo_root: Path, arguments: list[str]) -> set[str]:
    return _DEFAULT_GIT_ADAPTER.git_nul_paths(repo_root, arguments)


def git_tracked_paths(repo_root: Path, contract: dict[str, Any]) -> set[str]:
    return _DEFAULT_GIT_ADAPTER.git_tracked_paths(repo_root, contract)


def git_index_blobs(repo_root: Path, contract: dict[str, Any]) -> dict[str, str]:
    return _DEFAULT_GIT_ADAPTER.git_index_blobs(repo_root, contract)


def git_modified_paths(repo_root: Path, contract: dict[str, Any]) -> set[str]:
    return _DEFAULT_GIT_ADAPTER.git_modified_paths(repo_root, contract)


def git_ignored_paths(repo_root: Path, candidates: Iterable[str]) -> set[str]:
    return _DEFAULT_GIT_ADAPTER.git_ignored_paths(repo_root, candidates)


def git_revision(repo_root: Path) -> str:
    return _DEFAULT_GIT_ADAPTER.git_revision(repo_root)


def git_changed_paths(repo_root: Path, base: str) -> set[str]:
    return _DEFAULT_GIT_ADAPTER.git_changed_paths(repo_root, base)


def git_show(repo_root: Path, revision: str, relative_path: str) -> str | None:
    return _DEFAULT_GIT_ADAPTER.git_show(repo_root, revision, relative_path)
