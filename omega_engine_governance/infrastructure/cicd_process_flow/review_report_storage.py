"""Create-only retained audit report storage."""

from __future__ import annotations

import json
import os
import re
import secrets
import stat
from collections.abc import Mapping, Sequence
from pathlib import Path

from .review_contracts import DEFAULT_RETAINED_AUDIT_ROOT, PREFLIGHT_ACTOR, ReviewRefusal
from .review_runtime import (
    _assert_no_reparse_components,
    _canonical_existing_path,
    _inside_root,
    _path_has_reparse_attribute,
    _require_commit_oid,
    _utc_timestamp,
)


def _create_directory_tree(path: Path) -> Path:
    target = Path(os.path.abspath(path))
    missing: list[Path] = []
    current = target
    while not current.exists() and not current.is_symlink():
        missing.append(current)
        if current.parent == current:
            break
        current = current.parent
    _assert_no_reparse_components(current)
    for directory in reversed(missing):
        directory.mkdir()
        _assert_no_reparse_components(directory)
    canonical = _canonical_existing_path(target, label="audit output directory")
    if not canonical.is_dir():
        raise ReviewRefusal("INVALID_AUDIT_OUTPUT", "audit output target is not a directory")
    return canonical


def prepare_audit_report_directory(
    *,
    pr_number: str,
    head_oid: str,
    audited_worktree: Path,
    output_dir: str | os.PathLike[str] | None,
) -> Path:
    worktree = _canonical_existing_path(audited_worktree, label="audited worktree")
    head = _require_commit_oid(head_oid, field="headRefOid")
    if output_dir is not None:
        requested = Path(os.path.abspath(output_dir))
        _assert_no_reparse_components(requested)
        if _inside_root(worktree, requested):
            raise ReviewRefusal(
                "AUDIT_OUTPUT_INSIDE_LOCUS", "audit output directory is inside candidate locus"
            )
        target = _create_directory_tree(requested)
    else:
        requested_root = Path(os.path.abspath(DEFAULT_RETAINED_AUDIT_ROOT))
        _assert_no_reparse_components(requested_root)
        if _inside_root(worktree, requested_root):
            raise ReviewRefusal(
                "AUDIT_OUTPUT_INSIDE_LOCUS", "default retained-audit root is inside locus"
            )
        root = _create_directory_tree(requested_root)
        name = f"pr-{pr_number}-{head[:12]}-{_utc_timestamp()}-{secrets.token_hex(8)}"
        if re.fullmatch(
            rf"pr-{re.escape(pr_number)}-{head[:12]}-\d{{8}}T\d{{6}}Z-[0-9a-f]{{16}}",
            name,
        ) is None:
            raise ReviewRefusal("AUDIT_OUTPUT_NAME_REFUSED", "invalid report directory name")
        target = root / name
        target.mkdir()
        target = _canonical_existing_path(target, label="retained audit directory")
    if _inside_root(worktree, target):
        raise ReviewRefusal(
            "AUDIT_OUTPUT_INSIDE_LOCUS", "audit output directory is inside candidate locus"
        )
    _assert_no_reparse_components(target)
    return target


def assert_report_leaf_absent(path: Path) -> None:
    _assert_no_reparse_components(path.parent)
    if not os.path.lexists(path):
        return
    if _path_has_reparse_attribute(path):
        raise ReviewRefusal(
            "AUDIT_REPORT_REPARSE_REFUSED",
            f"audit report leaf is a symlink, junction, or reparse point: {path}",
        )
    try:
        metadata = os.lstat(path)
    except OSError as error:
        raise ReviewRefusal(
            "AUDIT_REPORT_LEAF_INSPECTION_FAILED",
            f"cannot inspect existing audit report leaf {path}: {error}",
        ) from error
    if not stat.S_ISREG(metadata.st_mode):
        raise ReviewRefusal(
            "AUDIT_REPORT_NONREGULAR_REFUSED", f"audit report leaf is not a regular file: {path}"
        )
    if metadata.st_nlink != 1:
        raise ReviewRefusal(
            "AUDIT_REPORT_MULTILINK_REFUSED",
            f"audit report leaf has {metadata.st_nlink} hard links: {path}",
        )
    raise ReviewRefusal(
        "AUDIT_REPORT_LEAF_EXISTS",
        f"audit report leaf already exists and cannot be overwritten: {path}",
    )


def write_exclusive_report_leaf(path: Path, content: str) -> None:
    assert_report_leaf_absent(path)
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL
    flags |= getattr(os, "O_BINARY", 0) | getattr(os, "O_NOFOLLOW", 0)
    try:
        descriptor = os.open(path, flags, 0o600)
    except FileExistsError as error:
        raise ReviewRefusal(
            "AUDIT_REPORT_LEAF_RACE_REFUSED",
            f"audit report leaf appeared before exclusive creation: {path}",
        ) from error
    except OSError as error:
        raise ReviewRefusal(
            "AUDIT_REPORT_CREATE_FAILED",
            f"cannot exclusively create audit report leaf {path}: {error}",
        ) from error
    try:
        metadata = os.fstat(descriptor)
        if not stat.S_ISREG(metadata.st_mode) or metadata.st_nlink != 1:
            raise ReviewRefusal(
                "AUDIT_REPORT_NONREGULAR_REFUSED", f"unsafe created audit report leaf: {path}"
            )
        remaining = memoryview(content.encode("utf-8"))
        while remaining:
            written = os.write(descriptor, remaining)
            if written <= 0:
                raise OSError("zero-byte write to audit report leaf")
            remaining = remaining[written:]
        os.fsync(descriptor)
        final_metadata = os.fstat(descriptor)
        if not stat.S_ISREG(final_metadata.st_mode) or final_metadata.st_nlink != 1:
            raise ReviewRefusal(
                "AUDIT_REPORT_LEAF_CHANGED",
                f"audit report leaf changed identity during write: {path}",
            )
    except OSError as error:
        raise ReviewRefusal(
            "AUDIT_REPORT_WRITE_FAILED", f"cannot durably write audit report leaf {path}: {error}"
        ) from error
    finally:
        os.close(descriptor)


def write_audit_reports(
    directory: Path,
    *,
    pr_number: str,
    payload: Mapping[str, object],
    report_lines: Sequence[str],
) -> tuple[Path, Path]:
    directory = _canonical_existing_path(directory, label="audit report directory")
    if not directory.is_dir():
        raise ReviewRefusal("INVALID_AUDIT_OUTPUT", "audit report target is not a directory")
    jsonl_path = directory / f"omc_report_pr{pr_number}.jsonl"
    markdown_path = directory / f"omc_report_pr{pr_number}.md"
    assert_report_leaf_absent(jsonl_path)
    assert_report_leaf_absent(markdown_path)
    jsonl = json.dumps(payload, ensure_ascii=False, sort_keys=True) + "\n"
    typed_checks = "\n".join(report_lines)
    markdown = f"""# Local Ruleset Preflight Report — PR #{pr_number}

- **Actor:** `{PREFLIGHT_ACTOR}`
- **Identity class:** local automated ruleset preflight
- **Requested head:** `{payload.get("requested_head_sha")}`
- **Expected main:** `{payload.get("base_sha")}`
- **Verdict:** `{payload.get("verdict")}`
- **AuthorityEffect:** `None`
- **Creates execution authority:** `false`

## Typed checks

{typed_checks}

This report is authority-null diagnostic evidence. It does not authorize execution or landing.
"""
    write_exclusive_report_leaf(jsonl_path, jsonl)
    write_exclusive_report_leaf(markdown_path, markdown)
    return markdown_path, jsonl_path
