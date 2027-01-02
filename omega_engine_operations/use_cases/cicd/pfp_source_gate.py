#!/usr/bin/env python3
"""PFP Source Gate: verifies ported files against SOURCE.json manifest.

AuthorityEffect: None. The gate reports findings; it grants no standing.

Rule (PFP Prove-Then-Move Plan 2026-11-17, Step S7):
Ported files from PFP are tracked in ``omega_engine/moscow/symbol_game/workflows/SOURCE.json``
with their source and ported LF-normalized SHA-256 digests. Ported files must
not be silently modified in anomalon: any edit must originate in PFP and be
brought in through ``port_from_pfp.py``.

Findings (each fails the gate):

  PORTED_FILE_MODIFIED <target>  the file's LF-normalized SHA-256 differs from SOURCE.json.
  PORTED_FILE_MISSING <target>   the file listed in SOURCE.json does not exist.
  SILENT_PORTED_EDIT <target>    the file was modified in anomalon without updating SOURCE.json.
  SOURCE_MANIFEST_MISSING       omega_engine/moscow/symbol_game/workflows/SOURCE.json not found.
  SOURCE_MANIFEST_CORRUPT       the manifest has an invalid shape, pin or file entry.
  PORTED_FILE_UNREADABLE        the target cannot be resolved safely and read.
  SOURCE_DIFF_UNAVAILABLE       the specified comparison could not be read.

Usage::

    python -m omega_engine_operations.use_cases.cicd.pfp_source_gate --repo-root . --base origin/main
    ... --report
"""

from __future__ import annotations

import argparse
import hashlib
import json
import re
import subprocess
from collections.abc import Sequence
from pathlib import Path
from typing import TypeGuard

SOURCE_MANIFEST_REL = "omega_engine/moscow/symbol_game/workflows/SOURCE.json"


def _git(root: Path, *args: str) -> str:
    try:
        res = subprocess.run(
            ["git", "-C", str(root), *args],
            capture_output=True,
            text=True,
            check=True,
        )
        return res.stdout
    except subprocess.CalledProcessError as exc:
        raise RuntimeError(f"git {' '.join(args)} failed: {exc.stderr}") from exc


def sha256_lf(path: Path) -> str:
    raw = path.read_bytes().replace(b"\r\n", b"\n")
    return hashlib.sha256(raw).hexdigest()


def _unique_object(pairs: list[tuple[str, object]]) -> dict[str, object]:
    obj: dict[str, object] = {}
    for key, value in pairs:
        if key in obj:
            raise ValueError(f"duplicate key {key!r}")
        obj[key] = value
    return obj


def _is_sha(value: object, length: int) -> TypeGuard[str]:
    return isinstance(value, str) and re.fullmatch(f"[0-9a-f]{{{length}}}", value) is not None


def _is_relative_path(value: object) -> TypeGuard[str]:
    return (
        isinstance(value, str)
        and not any(char in value for char in ("\\", "\x00", ":"))
        and all(part not in ("", ".", "..") for part in value.split("/"))
    )


def _validate_manifest(manifest: object) -> dict[str, str]:
    if not isinstance(manifest, dict):
        raise ValueError("expected a manifest object")
    if manifest.get("source_repository") != "dbccpage/proposal_fidelity_protocol_pfp":
        raise ValueError("expected the PFP source repository")
    if not _is_sha(manifest.get("source_commit"), 40):
        raise ValueError("expected a full source commit SHA")
    groups = manifest.get("files")
    if not isinstance(groups, dict) or not groups:
        raise ValueError("expected a nonempty files object")

    targets: dict[str, str] = {}
    seen: set[str] = set()
    for group, rows in groups.items():
        if not isinstance(rows, list) or not rows:
            raise ValueError(f"expected a nonempty file list in {group!r}")
        for index, row in enumerate(rows):
            if not isinstance(row, dict):
                raise ValueError(f"expected a file object at {group}[{index}]")
            target = row.get("target")
            ported_sha = row.get("ported_sha256")
            if not _is_relative_path(row.get("source")) or not _is_relative_path(target):
                raise ValueError(f"invalid relative path at {group}[{index}]")
            if not _is_sha(row.get("source_sha256_lf"), 64) or not _is_sha(ported_sha, 64):
                raise ValueError(f"invalid file SHA-256 at {group}[{index}]")
            folded_target = target.casefold()
            if folded_target in seen:
                raise ValueError(f"duplicate target {target!r}")
            seen.add(folded_target)
            targets[target] = ported_sha
    return targets


def _check(root: Path, base: str | None) -> tuple[dict | None, list[str]]:
    root = root.resolve()
    manifest_path = root / SOURCE_MANIFEST_REL
    try:
        manifest = json.loads(
            manifest_path.read_text(encoding="utf-8"), object_pairs_hook=_unique_object
        )
        ported_targets = _validate_manifest(manifest)
    except FileNotFoundError:
        return None, [f"SOURCE_MANIFEST_MISSING {SOURCE_MANIFEST_REL}"]
    except (OSError, ValueError) as err:
        return None, [f"SOURCE_MANIFEST_CORRUPT {SOURCE_MANIFEST_REL}: {err}"]

    findings: list[str] = []
    for target, expected_sha in ported_targets.items():
        try:
            file_path = (root / target).resolve()
            if not file_path.is_relative_to(root):
                findings.append(f"PORTED_FILE_UNREADABLE {target}: resolves outside repository")
                continue
            actual_sha = sha256_lf(file_path)
        except FileNotFoundError:
            findings.append(f"PORTED_FILE_MISSING {target}")
            continue
        except (OSError, RuntimeError, ValueError) as err:
            findings.append(f"PORTED_FILE_UNREADABLE {target}: {err}")
            continue

        if actual_sha != expected_sha:
            findings.append(
                f"PORTED_FILE_MODIFIED {target}: expected {expected_sha[:16]}..., got {actual_sha[:16]}..."
            )

    if base is not None:
        try:
            base_commit = _git(
                root, "rev-parse", "--verify", "--end-of-options", f"{base}^{{commit}}"
            ).strip()
            diff_files = _git(
                root, "diff", "--name-only", "-z", "--no-renames", f"{base_commit}...HEAD", "--"
            ).split("\0")
        except (OSError, RuntimeError) as err:
            findings.append(f"SOURCE_DIFF_UNAVAILABLE {base}: {err}")
        else:
            if SOURCE_MANIFEST_REL not in diff_files:
                for target in diff_files:
                    if target in ported_targets:
                        findings.append(
                            f"SILENT_PORTED_EDIT {target}: changed vs {base} without updating {SOURCE_MANIFEST_REL}"
                        )

    return manifest, findings


def find_findings(root: Path, base: str | None = None) -> list[str]:
    return _check(root, base)[1]


def check_source_json(root: Path, base: str | None = None) -> list[str]:
    """Verification entry point for pr_fast_gate."""
    return find_findings(root, base)


def main(argv: Sequence[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    parser.add_argument("--repo-root", type=Path, default=Path.cwd())
    parser.add_argument("--base", default=None, help="base git revision to check for silent edits")
    parser.add_argument("--report", action="store_true", help="print all verified files and counts")
    args = parser.parse_args(argv)

    manifest, findings = _check(args.repo_root, args.base)

    if args.report and manifest is not None:
        counts = {group: len(rows) for group, rows in manifest["files"].items()}
        print(f"PFP Source Gate: source commit {manifest['source_commit']}")
        for group, count in counts.items():
            print(f"  {group}: {count} files")
        print(f"  total: {sum(counts.values())} files")

    if findings:
        print(f"PFP Source Gate: FAIL ({len(findings)} findings)")
        for f in findings:
            print(f"  {f}")
        return 1

    print("PFP Source Gate: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
