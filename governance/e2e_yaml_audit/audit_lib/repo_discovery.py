"""Repository file discovery, Git-index case canonicalization, and test-attribute counters."""

from __future__ import annotations

import ast
import os
import re
import subprocess
from collections.abc import Iterable
from pathlib import Path

BUILD_SKIP_DIRS: frozenset[str] = frozenset(
    {
        "target",
        ".lake",
        "__pycache__",
        ".git",
        ".pytest_cache",
        ".ruff_cache",
        ".venv",
        "node_modules",
    }
)

_RUST_TEST_ATTR_RE = re.compile(r"#\s*\[\s*(?:core::prelude::v1::)?test\s*\]")
_RUST_LINE_TEST_ATTR_RE = re.compile(r"^\s*#\s*\[\s*(?:core::prelude::v1::)?test\s*\]", re.MULTILINE)
_RUST_ACTIVE_TEST_ATTR_RE = re.compile(
    r"#\s*\[\s*(?:(?:core\s*::\s*prelude\s*::\s*v1|tokio|async_std)\s*::\s*)?test(?:\s*\([^)]*\))?\s*\]"
)
_RUST_CFG_TEST_RE = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")
_RUST_CFG_NOT_TEST_RE = re.compile(r"#\s*\[\s*cfg\s*\(\s*not\s*\(\s*test\s*\)\s*\)\s*\]")
_RUST_PATH_ATTR_RE = re.compile(r'#\s*\[\s*path\s*=\s*"([^"]+)"\s*\]')
_RUST_CHAR_ESCAPE_RE = re.compile(
    r"^'\\(?:[nrt0'\"\\]|x[0-9a-fA-F]{2}|u\{(?:[0-9a-fA-F]_*){1,6}\})'"
)
_RUST_CFG_TEST_BLOCK_RE = re.compile(r"#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\]")
_LEAN_SORRY_RE = re.compile(r"\bsorry\b")
_LEAN_CHAR_ESCAPE_RE = re.compile(
    r"^'\\(?:[nrt0'\"\\]|x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4})'"
)
_RUST_MACRO_RULES_HEAD_RE = re.compile(
    r"\bmacro_rules\s*!\s*(?:r#)?[A-Za-z_][A-Za-z0-9_]*\s*([\{\(\[])"
)


def git_ls_files(
    repo_root: Path,
    *pathspecs: str,
    include_untracked: bool = False,
) -> list[str]:
    """Return sorted POSIX paths from `git ls-files -z`."""
    cmd = ["git", "-C", str(repo_root), "ls-files", "-z"]
    if include_untracked:
        cmd.extend(["--cached", "--others", "--exclude-standard"])
    if pathspecs:
        cmd.append("--")
        cmd.extend(pathspecs)
    proc = subprocess.run(
        cmd,
        capture_output=True,
        check=True,
    )
    raw = proc.stdout.decode("utf-8", errors="strict")
    return sorted(p for p in raw.split("\0") if p)


def walk_non_build_files(
    root: Path,
    skip_dirs: frozenset[str] = BUILD_SKIP_DIRS,
) -> tuple[list[str], int]:
    """Walk `root` skipping build/cache directories.

    Returns `(sorted_posix_rel_paths, dir_count)` where `dir_count` includes `root` itself.
    """
    if not root.is_dir():
        return [], 0

    rel_files: list[str] = []
    dir_count = 0
    for dirpath, dirnames, filenames in os.walk(root):
        dir_count += 1
        dirnames[:] = sorted(d for d in dirnames if d not in skip_dirs)
        cur = Path(dirpath)
        for fn in sorted(filenames):
            rel = (cur / fn).relative_to(root).as_posix()
            rel_files.append(rel)
    rel_files.sort()
    return rel_files, dir_count


def canonicalize_git_case(
    rel_paths: Iterable[str],
    git_paths: Iterable[str],
) -> dict[str, str]:
    """Map each input path to its canonical Git-index casing if present, else itself."""
    git_by_lower = {gp.lower(): gp for gp in git_paths}
    return {rp: git_by_lower.get(rp.lower(), rp) for rp in rel_paths}


_PLACED_DISPOSITIONS = {
    "moved",
    "already_at_destination",
    "already_relocated_before_this_move",
    "companion_moved",
}


def placed_lean_destinations(repo_root: Path) -> list[str]:
    """Lean files this placement put under ``fm/lean`` while their governance record stayed put."""
    ledger = repo_root / "dag" / "lean4_fm_placement.tsv"
    if not ledger.is_file():
        return []
    found: list[str] = []
    for line in ledger.read_text(encoding="utf-8").splitlines()[1:]:
        parts = line.split("\t")
        if len(parts) < 4:
            continue
        _source, dest, _blob, disposition = parts[:4]
        if disposition in _PLACED_DISPOSITIONS and dest.endswith(".lean") and (repo_root / dest).is_file():
            found.append(dest)
    return found


def discover_lean_files(repo_root: Path) -> tuple[list[str], list[str]]:
    """Return `(lean_rel_paths, doc_yaml_rel_paths)` relative to `repo_root`, Git-cased."""
    lean_root = repo_root / "lean4"
    walk_paths, _ = walk_non_build_files(lean_root)
    disk_full = [f"lean4/{p}" for p in walk_paths]

    governance_docs, _ = walk_non_build_files(repo_root / "governance/lean4")
    disk_full.extend(f"governance/lean4/{p}" for p in governance_docs if p.endswith(".lean.doc.yaml"))

    git_dir = repo_root / ".git"
    if git_dir.exists():
        try:
            git_lean = git_ls_files(repo_root, "lean4", "governance/lean4")
            case_map = canonicalize_git_case(disk_full, git_lean)
            disk_full = [case_map[p] for p in disk_full]
        except subprocess.CalledProcessError:
            pass

    lean_files = sorted(p for p in disk_full if p.endswith(".lean"))
    seen = set(lean_files)
    for dest in placed_lean_destinations(repo_root):
        if dest not in seen:
            lean_files.append(dest)
            seen.add(dest)
    lean_files.sort()
    doc_yamls = sorted(p for p in disk_full if p.endswith(".lean.doc.yaml"))
    return lean_files, doc_yamls


def discover_dag_non_derivations(repo_root: Path) -> list[str]:
    """Return sorted repo-relative POSIX paths in `dag/` outside `dag/derivations/`."""
    dag_root = repo_root / "dag"
    if not dag_root.is_dir():
        return []
    out: list[str] = []
    for entry in sorted(dag_root.iterdir()):
        if entry.name == "derivations":
            continue
        if entry.is_file():
            out.append(entry.relative_to(repo_root).as_posix())
        elif entry.is_dir():
            for sub_rel in walk_non_build_files(entry)[0]:
                out.append(f"dag/{entry.name}/{sub_rel}")
    return sorted(out)


def _replace_preserving_newlines(segment: str) -> str:
    return "".join("\n" if ch == "\n" else " " for ch in segment)


def strip_rust_comments_and_strings(text: str) -> str:
    """Strip Rust `//` line comments, balanced nested `/* ... */` block comments,
    string/byte-string/raw-string literals, and char literals while preserving newlines
    and keeping Rust lifetimes (`'a`, `'static`) intact.
    """
    n = len(text)
    i = 0
    out: list[str] = []
    while i < n:
        ch = text[i]

        # Line comment: // ... \n
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            i += 2
            out.append("  ")
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue

        # Nested block comment: /* ... */
        if ch == "/" and i + 1 < n and text[i + 1] == "*":
            depth = 1
            i += 2
            out.append("  ")
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "*":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif text[i] == "*" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            continue

        # Raw string / raw byte-string / raw C-string: r#*"..."#* / br#*"..."#* / cr#*"..."#*
        if ch in ("r", "b", "c") and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] == "_")):
            j = -1
            if ch == "r":
                j = i + 1
            elif i + 1 < n and text[i + 1] == "r":
                j = i + 2
            if j != -1:
                hashes = 0
                while j < n and text[j] == "#":
                    hashes += 1
                    j += 1
                if j < n and text[j] == '"':
                    out.append(" " * (j + 1 - i))
                    i = j + 1
                    end_marker = "#" * hashes
                    while i < n:
                        if text[i] == '"' and (hashes == 0 or text[i + 1 : i + 1 + hashes] == end_marker):
                            out.append(" " * (1 + hashes))
                            i += 1 + hashes
                            break
                        out.append("\n" if text[i] == "\n" else " ")
                        i += 1
                    continue

        # Standard / byte / C string literal: "..."
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                if c == "\\":
                    out.append(" ")
                    i += 1
                    if i < n:
                        out.append("\n" if text[i] == "\n" else " ")
                        i += 1
                elif c == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
            continue

        # Char / byte-char literal vs lifetime ('a, 'static)
        if ch == "'":
            if i + 1 < n and text[i + 1] == "\\":
                m_esc = _RUST_CHAR_ESCAPE_RE.match(text[i : i + 32])
                if m_esc is not None:
                    k = m_esc.end()
                    out.append(" " * k)
                    i += k
                    continue
            elif i + 2 < n and text[i + 1] not in ("'", "\\", "\n", "\r") and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue

        out.append(ch)
        i += 1

    return "".join(out)


def strip_rust_macro_rules(stripped_text: str) -> str:
    """Strip `macro_rules! <ident> { ... }` / `(...)` / `[...]` template blocks
    from comment-and-string-stripped Rust source while preserving newlines.
    """
    matching = {"{": "}", "(": ")", "[": "]"}
    out: list[str] = []
    pos = 0
    n = len(stripped_text)

    while pos < n:
        m = _RUST_MACRO_RULES_HEAD_RE.search(stripped_text, pos)
        if m is None:
            out.append(stripped_text[pos:])
            break

        out.append(stripped_text[pos : m.start()])
        out.append(_replace_preserving_newlines(stripped_text[m.start() : m.end()]))

        stack = [m.group(1)]
        k = m.end()
        block_start = k
        while k < n and stack:
            c = stripped_text[k]
            if c in matching:
                stack.append(c)
            elif c in ("}", ")", "]") and c == matching[stack[-1]]:
                stack.pop()
            k += 1
        out.append(_replace_preserving_newlines(stripped_text[block_start:k]))
        pos = k

    return "".join(out)


def count_rust_test_attrs(text: str) -> dict[str, int]:
    """Count Rust test-related attributes in source text."""
    cleaned = strip_rust_comments_and_strings(text)
    active_src = strip_rust_macro_rules(cleaned)
    return {
        "test_attrs": len(_RUST_TEST_ATTR_RE.findall(text)),
        "line_test_attrs": len(_RUST_LINE_TEST_ATTR_RE.findall(cleaned)),
        "active_test_attrs": len(_RUST_ACTIVE_TEST_ATTR_RE.findall(active_src)),
        "cfg_test": len(_RUST_CFG_TEST_RE.findall(cleaned)),
        "cfg_not_test": len(_RUST_CFG_NOT_TEST_RE.findall(cleaned)),
        "path_attrs": len(_RUST_PATH_ATTR_RE.findall(cleaned)),
    }


def count_python_test_defs(text: str) -> int:
    """Count `def test_*` / `async def test_*` functions/methods via Python AST (ignoring strings)."""
    tree = ast.parse(text)
    count = 0
    for node in ast.walk(tree):
        if isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)) and node.name.startswith("test_"):
            count += 1
    return count


def mask_rust_cfg_test_blocks(cleaned_text: str) -> str:
    """Mask `#[cfg(test)]` items/blocks from comment-and-string-stripped Rust source."""
    out: list[str] = []
    pos = 0
    n = len(cleaned_text)
    while pos < n:
        m = _RUST_CFG_TEST_BLOCK_RE.search(cleaned_text, pos)
        if m is None:
            out.append(cleaned_text[pos:])
            break
        out.append(cleaned_text[pos : m.start()])
        k = m.end()
        paren_depth = 0
        bracket_depth = 0
        while k < n:
            ck = cleaned_text[k]
            if ck == "(":
                paren_depth += 1
            elif ck == ")":
                if paren_depth > 0:
                    paren_depth -= 1
            elif ck == "[":
                bracket_depth += 1
            elif ck == "]":
                if bracket_depth > 0:
                    bracket_depth -= 1
            elif paren_depth == 0 and bracket_depth == 0 and ck in ("{", ";"):
                break
            k += 1
        if k < n and cleaned_text[k] == "{":
            depth = 1
            k += 1
            while k < n and depth > 0:
                if cleaned_text[k] == "{":
                    depth += 1
                elif cleaned_text[k] == "}":
                    depth -= 1
                k += 1
        elif k < n and cleaned_text[k] == ";":
            k += 1
        out.append(_replace_preserving_newlines(cleaned_text[m.start() : k]))
        pos = k
    return "".join(out)


def strip_lean_comments_and_strings(text: str) -> str:
    """Strip Lean 4 `--` line comments, nested `/- ... -/` block comments, and string literals."""
    n = len(text)
    i = 0
    out: list[str] = []
    while i < n:
        ch = text[i]
        if ch == "-" and i + 1 < n and text[i + 1] == "-":
            i += 2
            out.append("  ")
            while i < n and text[i] != "\n":
                out.append(" ")
                i += 1
            continue
        if ch == "/" and i + 1 < n and text[i + 1] == "-":
            depth = 1
            i += 2
            out.append("  ")
            while i < n and depth > 0:
                if text[i] == "/" and i + 1 < n and text[i + 1] == "-":
                    depth += 1
                    out.append("  ")
                    i += 2
                elif text[i] == "-" and i + 1 < n and text[i + 1] == "/":
                    depth -= 1
                    out.append("  ")
                    i += 2
                else:
                    out.append("\n" if text[i] == "\n" else " ")
                    i += 1
            continue
        if ch == '"':
            out.append(" ")
            i += 1
            while i < n:
                c = text[i]
                if c == "\\":
                    out.append(" ")
                    i += 1
                    if i < n:
                        out.append("\n" if text[i] == "\n" else " ")
                        i += 1
                elif c == '"':
                    out.append(" ")
                    i += 1
                    break
                else:
                    out.append("\n" if c == "\n" else " ")
                    i += 1
            continue
        if ch == "'" and (
            i == 0 or not (text[i - 1].isalnum() or text[i - 1] in ("_", "'", "!", "?"))
        ):
            if i + 1 < n and text[i + 1] == "\\":
                m_esc = _LEAN_CHAR_ESCAPE_RE.match(text[i : i + 10])
                if m_esc is not None:
                    k = m_esc.end()
                    out.append(" " * k)
                    i += k
                    continue
            elif i + 2 < n and text[i + 1] not in ("'", "\\", "\n", "\r") and text[i + 2] == "'":
                out.append("   ")
                i += 3
                continue
        out.append(ch)
        i += 1
    return "".join(out)


def has_lean_sorry(text: str) -> bool:
    """Return True if Lean 4 source contains active `sorry` outside comments/strings."""
    return _LEAN_SORRY_RE.search(strip_lean_comments_and_strings(text)) is not None
