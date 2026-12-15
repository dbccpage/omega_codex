#!/usr/bin/env python3
"""Refresh or verify archived CODA component release archives."""

from __future__ import annotations

import argparse
import importlib.util
import re
from pathlib import Path

REPO_ROOT = Path(__file__).resolve().parents[2]
ROOT = REPO_ROOT / "omega_engine_atlas"
TOOL = REPO_ROOT / "omega_engine_atlas" / "_kits" / "paper_template" / "tools" / "rebuild_release.py"
SPEC = importlib.util.spec_from_file_location("canonical_release_rebuild", TOOL)
if SPEC is None or SPEC.loader is None:
    raise RuntimeError(f"Cannot load canonical release tool: {TOOL}")
_release = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(_release)

# Keep the test and CLI surface while sharing all archive and manifest rules.
ZIP_DATE = _release.ZIP_DATE
sha256_file = _release.sha256_file
archive_path = _release.archive_path
refresh = _release.refresh
validate = _release.validate


def package_path(name: str) -> Path:
    if not re.fullmatch(r"[a-z0-9_]+", name):
        raise ValueError(f"invalid package name: {name}")
    package = ROOT / name
    if not package.is_dir():
        raise ValueError(f"unknown package: {name}")
    return package


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("packages", nargs="+", help="archived CODA component package names")
    parser.add_argument("--check", action="store_true")
    parser.add_argument("--include", action="append", default=[], help="package-relative file to add to the release")
    args = parser.parse_args()
    if args.check and args.include:
        parser.error("--include cannot be combined with --check")
    failed = False
    for name in args.packages:
        try:
            package = package_path(name)
            if not args.check:
                refresh(package, tuple(args.include))
            errors = validate(package)
        except (OSError, UnicodeError, ValueError) as error:
            errors = [str(error)]
        if errors:
            failed = True
            for error in errors:
                print(f"FAIL {name}: {error}")
        else:
            print(f"OK {name}: manifests and deterministic ZIP agree")
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
