#!/usr/bin/env python3
"""Align archived CODA component release identity fields with an explicit date.

Historical change-log entries and past verification dates are left intact.
"""

from __future__ import annotations

import argparse
import datetime
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2] / "omega_engine_atlas"
PACKAGES = tuple(
    p.name for p in sorted(ROOT.iterdir()) if p.is_dir() and (p / "zenodo_metadata.json").is_file()
)
DATE = r"\d{4}-\d{2}-\d{2}"


def update(path: Path, pattern: str, day: str, *, required: bool = False, count: int = 1) -> bool:
    if not path.is_file():
        if required:
            raise ValueError(f"missing required release file: {path}")
        return False
    original = path.read_text(encoding="utf-8")
    revised, matches = re.subn(pattern, lambda m: m.group(1) + day, original, count=count, flags=re.MULTILINE)
    if required and matches != 1:
        raise ValueError(f"expected one active release date in {path}, found {matches}")
    if revised != original:
        path.write_text(revised, encoding="utf-8", newline="")
        return True
    return False


def sync_package(name: str, day: str) -> list[str]:
    if name not in PACKAGES:
        raise ValueError(f"unknown archived CODA component: {name}")
    package = ROOT / name
    manuscripts = [p for p in package.glob("*.md") if p.name != "README.md" and not p.stem.endswith(("_change_log", "_claim_ledger", "_supplement"))]
    if len(manuscripts) != 1:
        raise ValueError(f"expected one manuscript in {package}, found {[p.name for p in manuscripts]}")
    manuscript = manuscripts[0]
    changed: list[str] = []

    targets = [
        (package / "zenodo_metadata.json", rf'^(\s*"publication_date"\s*:\s*"){DATE}', True),
        (package / "CITATION.cff", rf'^(date-released:\s*){DATE}', False),
        (manuscript, rf'^(\*\*Date:\*\*\s*){DATE}', True),
        (manuscript.with_suffix(".tex"), rf'^(\\textbf\{{Date:\}}\s*){DATE}', True),
        (package / "README.md", rf'^(\*\*(?:Release date|Date):\*\*\s*){DATE}', False),
        (package / "README.md", rf'^(\*\*Version:\*\*[^\r\n]*?·\s*\*\*Date:\*\*\s*){DATE}', False),
        (package / "README.md", rf'^(Version\s+[^\r\n]*?\s*[·,]\s*){DATE}', False),
        (package / "README.md", rf'^(The ZIP dated\s+){DATE}', False),
        (package / f"{manuscript.stem}_claim_ledger.md", rf'^(\*\*Date:\*\*\s*`?){DATE}', False),
        (package / f"{manuscript.stem}_claim_ledger.md", rf'(canonical version:[^\r\n]*?date:\s*`?){DATE}', False),
        (package / f"{manuscript.stem}_claim_ledger.md", rf'(preprint dated\s+){DATE}', False),
        (package / "docs" / "000_quick_start.md", rf'^(\*\*Version:\*\*[^\r\n]*?\(){DATE}', False),
        (package / "docs" / "lean_claim_map.md", rf'^(\*\*Version:\*\*[^\r\n]*?\(){DATE}', False),
        (package / "docs" / "descriptions.md", rf'^(Version\s+[^\r\n]*?\s*·\s*){DATE}', False),
        (package / "docs" / "coda_gtla_math_spine.md", rf'^(\*\*Date:\*\*\s*){DATE}', False),
        (package / "docs" / "claim_code_map.yaml", rf'^(date:\s*){DATE}', False),
    ]
    for path, pattern, required in targets:
        if update(path, pattern, day, required=required):
            changed.append(str(path.relative_to(ROOT)))
    return changed


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("papers", nargs="*", choices=PACKAGES)
    parser.add_argument("--date", default=datetime.date.today().isoformat())
    args = parser.parse_args()
    day = datetime.date.fromisoformat(args.date).isoformat()
    for name in args.papers or PACKAGES:
        changed = sync_package(name, day)
        print(f"{name}: aligned {len(changed)} active release files to {day}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
