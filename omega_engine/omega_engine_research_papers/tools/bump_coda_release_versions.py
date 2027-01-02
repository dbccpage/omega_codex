#!/usr/bin/env python3
"""Bump each selected archived CODA component release across its active files.

Past change-log entries are preserved. Rebuild PDFs, manifests, and ZIPs after use.
"""

from __future__ import annotations

import argparse
import datetime
import json
import os
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "omega_engine_atlas"
PACKAGES = tuple(
    p.name for p in sorted(ROOT.iterdir()) if p.is_dir() and (p / "zenodo_metadata.json").is_file()
)
TEXT_SUFFIXES = {".md", ".tex", ".json", ".cff", ".toml", ".yaml", ".ipynb", ".py", ".lean"}
PRUNE_DIRS = {".lake", ".git", ".venv", "__pycache__", ".pytest_cache", ".mypy_cache", ".ruff_cache"}


def bump(name: str) -> tuple[str, str, int]:
    package = ROOT / name
    metadata_path = package / "zenodo_metadata.json"
    metadata = json.loads(metadata_path.read_text(encoding="utf-8"))
    old = metadata["version"]
    match = re.fullmatch(r"(\d+)\.(\d+)\.(\d+)", old)
    if match is None:
        raise ValueError(f"{name}: non-semver release version {old!r}")
    new = f"{match.group(1)}.{match.group(2)}.{int(match.group(3)) + 1}"
    version_pattern = re.compile(rf"(?<![\d.]){re.escape(old)}(?![\d.])")
    changed = 0
    for directory, dirs, files in os.walk(package):
        dirs[:] = [d for d in dirs if d not in PRUNE_DIRS]
        for filename in files:
            path = Path(directory) / filename
            if path.suffix.lower() not in TEXT_SUFFIXES or path.name.endswith("_change_log.md"):
                continue
            original = path.read_text(encoding="utf-8")
            revised = version_pattern.sub(new, original)
            if name == "cs":
                revised = re.sub(r"v1\.1(?![\d.])", "v1.1.1", revised)
            if revised != original:
                path.write_text(revised, encoding="utf-8", newline="")
                changed += 1
    lock = package / "uv.lock"
    if lock.is_file():
        original = lock.read_text(encoding="utf-8")
        revised, hits = re.subn(
            rf'(?m)^(name = "[^"]+"\nversion = "){re.escape(old)}("\nsource = \{{ editable = "\." \}})',
            lambda m: m.group(1) + new + m.group(2), original,
        )
        if hits > 1:
            raise ValueError(f"{name}: multiple editable lockfile package entries")
        if revised != original:
            lock.write_text(revised, encoding="utf-8", newline="")
            changed += 1
    changelogs = list(package.glob("*_change_log.md"))
    if len(changelogs) == 1:
        changelog = changelogs[0]
        existing = changelog.read_text(encoding="utf-8")
        heading = f"## {datetime.date.today().isoformat()} — release candidate {new}"
        if heading not in existing:
            changelog.write_text(
                heading + "\n\nAligned manuscript, code, citation metadata, and rebuilt release artifacts after the review corrections. Historical versions and unresolved claim obligations remain recorded below.\n\n" + existing,
                encoding="utf-8", newline="",
            )
            changed += 1
    return old, new, changed


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("papers", nargs="*", choices=PACKAGES)
    args = parser.parse_args()
    for name in args.papers or PACKAGES:
        old, new, changed = bump(name)
        print(f"{name}: {old} -> {new}; {changed} active files updated")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
