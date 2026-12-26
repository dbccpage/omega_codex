"""Transitive import walk from the last-literal readout module.

Resolves Lean imports by path suffix. A guillemet name is one path component.
Does not treat a Math/ directory as a Mathlib import.
"""

from __future__ import annotations

import os
import re
import sys
from collections import deque
from pathlib import Path


ENTRY = "fm/lean/Aleph/0.8.1.0.4.LastLiteralReportReadout.lean"
IMP_RE = re.compile(r"^import\s+(\S+)", re.M)


def module_key(mod: str) -> str:
    parts = []
    buf = []
    i = 0
    while i < len(mod):
        ch = mod[i]
        if ch == "\u00ab":
            if buf:
                parts.extend("".join(buf).split("."))
                buf = []
            end = mod.find("\u00bb", i + 1)
            if end < 0:
                parts.append(mod[i + 1 :])
                break
            parts.append(mod[i + 1 : end])
            i = end + 1
        elif ch == ".":
            parts.append("".join(buf))
            buf = []
            i += 1
        else:
            buf.append(ch)
            i += 1
    if buf:
        parts.extend("".join(buf).split("."))
    return "/".join(part for part in parts if part)


def build_index(root: str) -> dict[str, list[str]]:
    index: dict[str, list[str]] = {}
    for dirpath, _, filenames in os.walk(root):
        rel_dir = os.path.relpath(dirpath, root).replace("\\", "/")
        if rel_dir == ".lake" or rel_dir.startswith(".lake/") or ".git" in rel_dir.split("/"):
            continue
        for name in filenames:
            if not name.endswith(".lean"):
                continue
            rel = os.path.relpath(os.path.join(dirpath, name), root).replace("\\", "/")
            stem = rel[:-5]
            index.setdefault(stem, []).append(rel)
            parts = stem.split("/")
            for i in range(len(parts)):
                key = "/".join(parts[i:])
                index.setdefault(key, []).append(rel)
    return index


def resolve(index, mod: str):
    hits = sorted(
        set(index.get(module_key(mod), [])),
        key=lambda path: (0 if path.startswith("fm/lean/") else 1, len(path), path),
    )
    return hits


def audit_root(args: list[str]) -> str:
    """Default to the checkout containing this script, preserving the root override."""
    return os.path.abspath(args[0]) if args else str(Path(__file__).resolve().parents[2])


def main() -> None:
    root = audit_root(sys.argv[1:])
    index = build_index(root)
    start = os.path.normpath(os.path.join(root, ENTRY.replace("/", os.sep)))
    seen = set()
    queue = deque([start])
    missing = []
    ambiguous = []
    mathlib_files = []
    order = []
    while queue:
        path = os.path.normpath(queue.popleft())
        if path in seen:
            continue
        if not os.path.isfile(path):
            missing.append(path)
            continue
        seen.add(path)
        rel = os.path.relpath(path, root).replace("\\", "/")
        order.append(rel)
        text = Path(path).read_text(encoding="utf-8", errors="replace")
        if re.search(r"^import\s+Mathlib\b", text, re.M) or "Mathlib" in text:
            mathlib_files.append(rel)
        for mod in IMP_RE.findall(text):
            if mod == "Mathlib" or mod.startswith("Mathlib."):
                mathlib_files.append(f"{rel} imports {mod}")
                continue
            hits = resolve(index, mod)
            if not hits:
                missing.append(mod)
                continue
            if len(hits) > 1:
                ambiguous.append((mod, hits))
            queue.append(os.path.join(root, hits[0].replace("/", os.sep)))

    print(f"entry {ENTRY}")
    print("resolver path-suffix guillemet-component prefer fm/lean then shorter path")
    print(f"files {len(order)}")
    print(f"mathlib_hits {len(set(mathlib_files))}")
    print(f"ambiguous {len(ambiguous)}")
    print(f"missing {len(missing)}")
    for item in sorted(set(mathlib_files)):
        print(f"MATHLIB {item}")
    for mod, hits in ambiguous:
        print(f"AMBIG {mod}")
        for hit in hits:
            print(f"  {hit}")
    for item in missing:
        print(f"MISSING {item}")
    print("--- closure ---")
    for rel in order:
        print(rel)
    if mathlib_files or ambiguous or missing:
        raise SystemExit(1)


if __name__ == "__main__":
    main()
