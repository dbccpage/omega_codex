"""Verify or refresh the exact tracked layout under dag/derivations."""

from __future__ import annotations

import argparse
import hashlib
import json
from collections import Counter
from pathlib import Path, PurePosixPath
import re
import subprocess
import unicodedata
from typing import Any

SCOPE = "dag/derivations"
MANIFEST = "dag/derivations_layout.json"
LEGACY_REVISION = "f414db1a5c1cb9ba416cc8825ea5e37ebcdf0387"
ROOT = Path(__file__).resolve().parents[2]
SNAKE = r"[a-z0-9]+(?:_[a-z0-9]+)*"
STAGE = re.compile(rf"(?P<number>[0-9]{{2}})_{SNAKE}")
OBLIGATION = re.compile(rf"(?:der|owe|img)_[0-9]+_{SNAKE}")
FILE_STEM = re.compile(SNAKE)
CLAIM_FILE = re.compile(rf"(?:der|owe|img|tfq)_[0-9]+_{SNAKE}")
RESERVED = re.compile(r"(?:con|prn|aux|nul|com[1-9]|lpt[1-9])(?:\..*)?", re.IGNORECASE)
SPECIAL_FILES = frozenset({"README.md", "CLAIM_LEDGER.md", ".gitattributes", ".gitkeep"})
LEGACY_COMPANION_STAGES = frozenset({"02_genesis_original_open"})
PYTHON_PACKAGE_FILES = frozenset({"__init__.py", "__main__.py"})
TYPES = {
    ".csv": "table", ".ebnf": "grammar", ".json": "record", ".jsonl": "record", ".lean": "source",
    ".log": "receipt", ".md": "prose", ".pdf": "document", ".py": "source",
    ".rs": "source", ".sha256": "receipt", ".sql": "source", ".svg": "figure", ".toml": "config",
    ".tsv": "table", ".txt": "text", ".yaml": "record",
}
FOLDER_ROLES = frozenset({"stage", "obligation", "support", "review", "archive"})


def _git(root: Path, *args: str) -> bytes:
    return subprocess.check_output(["git", "-C", str(root), *args])


def _paths(root: Path, revision: str | None = None) -> set[str]:
    if revision is None:
        raw = _git(root, "ls-files", "--cached", "--others", "--exclude-standard", "-z", "--", SCOPE)
    else:
        raw = _git(root, "ls-tree", "-r", "-z", revision, "--", SCOPE)
        files = []
        for entry in raw.split(b"\0"):
            if not entry:
                continue
            info, path = entry.split(b"\t", 1)
            mode, kind, _ = info.split()
            if mode not in {b"100644", b"100755"} or kind != b"blob":
                raise ValueError(f"Expected a regular file at {path.decode('utf-8')}")
            files.append(path)
        return {p.decode("utf-8").removeprefix(SCOPE + "/") for p in files}
    return {p.decode("utf-8").removeprefix(SCOPE + "/") for p in raw.split(b"\0") if p}


def _directories(paths: set[str]) -> set[str]:
    return {p.as_posix() for name in paths for p in PurePosixPath(name).parents if p.parts}


def _file_type(name: str) -> str:
    if name in {".gitattributes", ".gitkeep"}:
        return "control"
    suffix = PurePosixPath(name).suffix.lower()
    return TYPES.get(suffix, f"retained:{suffix or '(no extension)'}")


def _content_counts(paths: set[str]) -> dict[str, Any]:
    dirs = _directories(paths)
    extensions = Counter(PurePosixPath(p).suffix.lower() or "(no extension)" for p in paths)
    kinds = Counter(_file_type(PurePosixPath(p).name) for p in paths)
    digest = hashlib.sha256("\0".join(sorted(paths)).encode("utf-8")).hexdigest()
    return {
        "folders": len(dirs),
        "files": len(paths),
        "file_extensions": dict(sorted(extensions.items())),
        "file_types": dict(sorted(kinds.items())),
        "paths_sha256": digest,
    }


def _problems(paths: set[str], baseline: set[str], registry: dict[str, Any]) -> list[str]:
    errors = []
    old_dirs = _directories(baseline)
    dirs = _directories(paths)
    top = {name for name in dirs if "/" not in name}
    old_top = {name for name in old_dirs if "/" not in name}
    if set(registry) != top:
        errors.append(f"Declare additions and retirements in folders: added={sorted(top - set(registry))}, "
                      f"absent={sorted(set(registry) - top)}")

    by_number = Counter(m["number"] for name in top if (m := STAGE.fullmatch(name)))
    for folder, entry in sorted(registry.items()):
        role = entry.get("role")
        label = entry.get("title")
        if role not in FOLDER_ROLES or not isinstance(label, str) or not label.strip():
            errors.append(f"{folder}: supply a folder role and a readable title")
        if folder in old_top:
            continue
        stage = STAGE.fullmatch(folder)
        if role == "stage":
            if not stage or (by_number[stage["number"]] > 1 and folder not in LEGACY_COMPANION_STAGES):
                errors.append(f"{folder}: new stages require an unused two-digit number and a topic")
        elif role == "obligation":
            if not OBLIGATION.fullmatch(folder):
                errors.append(f"{folder}: dossier needs its native claim prefix and decimal ID")
        elif not FILE_STEM.fullmatch(folder) or stage or OBLIGATION.fullmatch(folder):
            errors.append(f"{folder}: named folder needs an unnumbered lower snake_case name")

    for name in sorted(dirs - old_dirs):
        if "/" in name and not FILE_STEM.fullmatch(PurePosixPath(name).name):
            errors.append(f"{name}/: new subfolders use ASCII lower snake_case")
    for entry in sorted(paths - baseline):
        file = PurePosixPath(entry)
        if len(file.parts) == 1 and file.name not in SPECIAL_FILES:
            errors.append(f"{entry}: place new material inside its declared folder")
        elif file.suffix == ".lean":
            errors.append(f"{entry}: Lean modules belong in their maintained formal source home")
        elif file.name not in SPECIAL_FILES | PYTHON_PACKAGE_FILES and (file.suffix not in TYPES or not FILE_STEM.fullmatch(file.stem)):
            errors.append(f"{entry}: new files use ASCII lower snake_case and a declared extension")
        elif file.suffix == ".md" and file.stem.startswith(("der_", "owe_", "img_", "tfq_")) and not CLAIM_FILE.fullmatch(file.stem):
            errors.append(f"{entry}: claim filenames use a claim prefix, decimal ID and subject")
        if any(RESERVED.fullmatch(part) for part in file.parts):
            errors.append(f"{entry}: reserved Windows path component")

    folded: dict[str, str] = {}
    for path in sorted(paths | dirs):
        previous = folded.setdefault(unicodedata.normalize("NFC", path).casefold(), path)
        if previous != path:
            errors.append(f"{previous} and {path}: case-insensitive path collision")
    return errors


def catalogue(paths: set[str], baseline: set[str], manifest: dict[str, Any]) -> dict[str, Any]:
    if manifest.get("version") != 1 or manifest.get("scope") != SCOPE:
        raise ValueError("Unsupported layout manifest")
    if manifest.get("legacy_revision") != LEGACY_REVISION:
        raise ValueError("Legacy exceptions must match the reviewed Git edition")
    registry = manifest["folders"]
    errors = _problems(paths, baseline, registry)
    if errors:
        raise ValueError("\n".join(errors))
    folders = {}
    for folder, entry in sorted(registry.items()):
        members = {path.removeprefix(folder + "/") for path in paths if path.startswith(folder + "/")}
        folders[folder] = {"role": entry["role"], "title": entry["title"], **_content_counts(members)}
    return {
        "version": 1, "scope": SCOPE, "legacy_revision": manifest["legacy_revision"],
        "top_level_folders": len(folders),
        "root_files": sorted(path for path in paths if "/" not in path),
        "totals": _content_counts(paths),
        "folders": folders,
    }


def verify_revision(root: Path, commit: str) -> dict[str, Any]:
    """Check a sealed tree and return its verified layout metadata."""
    manifest = json.loads(_git(root, "show", f"{commit}:{MANIFEST}"))
    actual = catalogue(_paths(root, commit), _paths(root, LEGACY_REVISION), manifest)
    if actual != manifest:
        raise ValueError(f"Stored derivation layout differs from the Git tree at {commit}")
    return actual


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("action", choices=("check", "refresh"))
    parser.add_argument("--revision", help="check a committed Git edition rather than the worktree")
    args = parser.parse_args()
    if args.action == "refresh" and args.revision:
        parser.error("refresh records the current worktree")
    revision = None
    if args.revision:
        revision = _git(ROOT, "rev-parse", "--verify", "--end-of-options", f"{args.revision}^{{commit}}").decode().strip()
    raw = _git(ROOT, "show", f"{revision}:{MANIFEST}") if revision else (ROOT / MANIFEST).read_bytes()
    manifest = json.loads(raw)
    paths = _paths(ROOT, revision)
    if args.revision is None:
        missing = sorted(p for p in paths if not (ROOT / SCOPE / p).is_file() or (ROOT / SCOPE / p).is_symlink())
        if missing:
            parser.exit(1, f"Missing tracked paths. Stage confirmed moves before checking: {missing[:12]}\n")
    try:
        actual = catalogue(paths, _paths(ROOT, LEGACY_REVISION), manifest)
    except ValueError as error:
        parser.exit(1, f"{error}\n")
    if args.action == "refresh":
        (ROOT / MANIFEST).write_bytes((json.dumps(actual, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
    elif actual != manifest:
        drift = sorted(name for name, row in actual["folders"].items() if row != manifest["folders"].get(name))
        parser.exit(1, f"Layout census changed: {drift or '(root files or total)'}. Review, then refresh.\n")
    counts = actual["totals"]
    print(f"{actual['top_level_folders']} top-level folders, {counts['folders']} folders in total, "
          f"and {counts['files']} files under {SCOPE}.")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
