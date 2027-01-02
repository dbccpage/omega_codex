"""Normalize dirty input files in prep_area to headed markdown.

Consolidates all normalization logic from run_omega.py.
"""

import json
import re
import uuid
from pathlib import Path
from typing import Any

from courage.config import Paths


# ── Format Detection ──────────────────────────────────────────────


class _FileFormat:
    VALID_JSON = "valid_json"
    BROKEN_JSON = "broken_json"
    CLEAN_MARKDOWN = "clean_markdown"
    HEADLESS_MARKDOWN = "headless_markdown"
    UNKNOWN = "unknown"


def _detect_format(text: str, extension: str) -> str:
    """Detect actual format by trying to parse, not trusting the extension."""
    stripped = text.strip()
    if stripped.startswith(("{", "[")):
        try:
            json.loads(stripped)
            return _FileFormat.VALID_JSON
        except json.JSONDecodeError:
            return _FileFormat.BROKEN_JSON
    if extension in (".md", ".markdown", ".txt"):
        lines = stripped.split("\n", 5)
        has_heading = any(line.strip().startswith("#") for line in lines[:5])
        return _FileFormat.CLEAN_MARKDOWN if has_heading else _FileFormat.HEADLESS_MARKDOWN
    return _FileFormat.UNKNOWN


def _looks_like_json(text: str) -> bool:
    stripped = text.strip()
    if not stripped:
        return False
    if stripped[0] in "{[":
        return True
    lines = stripped.split("\n", 3)
    for line in lines:
        line = line.strip()
        if line and line[0] in "{[":
            return True
    return False


def _repair_json(text: str) -> dict | list | None:
    """Try multiple strategies to salvage broken JSON."""
    stripped = text.strip()
    # Strategy 1: raw parse
    try:
        return json.loads(stripped)
    except json.JSONDecodeError:
        pass
    # Strategy 2: strip trailing commas
    clean = re.sub(r",\s*([}\]])", r"\1", stripped)
    try:
        return json.loads(clean)
    except json.JSONDecodeError:
        pass
    # Strategy 3: JSONL (one object per line)
    results = []
    for line in stripped.split("\n"):
        line = line.strip().rstrip(",")
        if not line or line in ("[", "]"):
            continue
        try:
            results.append(json.loads(line))
        except json.JSONDecodeError:
            continue
    if results:
        return results
    # Strategy 4: wrapped in code fence
    match = re.search(r"```(?:json)?\s*\n(.*?)```", stripped, re.DOTALL)
    if match:
        try:
            return json.loads(match.group(1).strip())
        except json.JSONDecodeError:
            pass
    # Strategy 5: extract first { ... }
    start = stripped.find("{")
    end = stripped.rfind("}") + 1
    if start >= 0 and end > start:
        try:
            return json.loads(stripped[start:end])
        except json.JSONDecodeError:
            pass
    return None


# ── Markdown Rendering ────────────────────────────────────────────


def _nice_key(key: str) -> str:
    return key.replace("_", " ").replace("-", " ").title()


def _derive_title(data: Any, source_name: str) -> str:
    if isinstance(data, dict):
        for k in ("title", "name", "subject", "topic", "heading", "id"):
            if k in data and isinstance(data[k], str):
                return data[k]
    return source_name.rsplit(".", 1)[0].replace("_", " ").replace("-", " ").title()


def _render_dict(d: dict, lines: list[str], depth: int) -> None:
    for key, value in d.items():
        if isinstance(value, str):
            if "\n" in value or len(value) > 120:
                lines.append(f"\n**{_nice_key(key)}:**\n\n{value.strip()}\n")
            else:
                lines.append(f"- **{_nice_key(key)}:** {value}")
        elif isinstance(value, (int, float, bool)):
            lines.append(f"- **{_nice_key(key)}:** {value}")
        elif isinstance(value, list):
            lines.append(f"\n{'#' * min(depth + 2, 6)} {_nice_key(key)}\n")
            _render_list(value, lines, depth + 1, parent_key=key)
        elif isinstance(value, dict):
            lines.append(f"\n{'#' * min(depth + 2, 6)} {_nice_key(key)}\n")
            _render_dict(value, lines, depth + 1)
        elif value is None:
            lines.append(f"- **{_nice_key(key)}:** *(not specified)*")


def _item_heading(item: dict, index: int, parent_key: str = "") -> str:
    for k in ("name", "title", "role", "id", "label"):
        if k in item and isinstance(item[k], str):
            return item[k]
    if parent_key:
        singular = parent_key.rstrip("s")
        return f"{_nice_key(singular)} {index + 1}"
    return f"Item {index + 1}"


def _render_list(items: list, lines: list[str], depth: int, parent_key: str = "") -> None:
    for i, item in enumerate(items):
        if isinstance(item, dict):
            heading = _item_heading(item, i, parent_key)
            lines.append(f"\n{'#' * min(depth + 2, 6)} {heading}\n")
            _render_dict(item, lines, depth + 1)
        elif isinstance(item, str):
            lines.append(f"- {item}")
        else:
            lines.append(f"- {item}")


def _json_to_markdown(data: dict | list, source_name: str) -> str:
    title = _derive_title(data, source_name)
    lines = [f"---", f"title: {title}", f"source: {source_name}",
             f"format: json_to_markdown", f"---", f"", f"# {title}", ""]
    if isinstance(data, dict):
        _render_dict(data, lines, depth=0)
    elif isinstance(data, list):
        _render_list(data, lines, depth=0, parent_key=source_name)
    return "\n".join(lines) + "\n"


def _normalize_markdown(text: str, source_name: str) -> str:
    lines = text.strip().split("\n", 1)
    first_line = lines[0].strip()
    if first_line.startswith("---"):
        return text.strip() + "\n"
    if first_line.startswith("#"):
        title = first_line.lstrip("# ").strip()
        return f"---\ntitle: {title}\nsource: {source_name}\n---\n\n{text.strip()}\n"
    return _add_headers_to_headless(text, source_name)


def _add_headers_to_headless(text: str, source_name: str) -> str:
    title = source_name.rsplit(".", 1)[0].replace("_", " ").replace("-", " ").title()
    lines = text.strip().split("\n")
    result = [f"---", f"title: {title}", f"source: {source_name}", f"---", f"", f"# {title}", ""]
    for line in lines:
        stripped = line.strip()
        if not stripped:
            result.append("")
            continue
        if len(stripped) < 80 and not stripped.endswith((".", "!", "?", ",", ":", ";")):
            if not stripped.startswith("#"):
                result.append(f"\n## {stripped}")
                continue
        result.append(line)
    return "\n".join(result) + "\n"


def _normalize_file(path: Path, verbose: bool = True) -> tuple[str | None, str]:
    try:
        text = path.read_text(encoding="utf-8")
    except (UnicodeDecodeError, OSError):
        try:
            text = path.read_text(encoding="latin-1")
        except (UnicodeDecodeError, OSError):
            return None, "unreadable"
    if not text.strip():
        return None, "empty"
    ext = path.suffix.lower()
    fmt = _detect_format(text, ext)
    if verbose:
        print(f"  [{fmt:>20}]  {path.name}", end="")
    if fmt == _FileFormat.VALID_JSON:
        data = json.loads(text.strip())
        return _json_to_markdown(data, path.name), fmt
    if fmt == _FileFormat.BROKEN_JSON:
        data = _repair_json(text)
        if data:
            return _json_to_markdown(data, path.name), fmt
        return None, fmt
    if fmt in (_FileFormat.CLEAN_MARKDOWN, _FileFormat.HEADLESS_MARKDOWN):
        return _normalize_markdown(text, path.name), fmt
    if _looks_like_json(text):
        data = _repair_json(text)
        if data:
            return _json_to_markdown(data, path.name), "json_recovered"
    return _normalize_markdown(text, path.name), "fallback_markdown"


# ── Command ───────────────────────────────────────────────────────


def run(root: Path, flags: list[str]) -> None:
    """Normalize dirty input files in prep_area to headed markdown."""
    paths = Paths(root)
    prep_area = paths.prep_area
    normalized_dir = paths.normalized_dir

    dry_run = "--dry-run" in flags
    quiet = "--quiet" in flags
    single_file = None
    for i, f in enumerate(flags):
        if f in ("--file", "-f") and i + 1 < len(flags):
            single_file = flags[i + 1]

    scan_root = prep_area
    if single_file:
        p = Path(single_file)
        if not p.exists() and not p.is_absolute() and p.parent == Path("."):
            p = prep_area / p.name
        if p.is_dir():
            scan_root = p
            files = sorted(f for f in p.rglob("*") if f.is_file() and f.name != ".gitkeep")
            if not files:
                print(f"[INFO] No files found in {p}")
                return
        elif p.is_file():
            scan_root = p.parent
            files = [p]
        else:
            print(f"[ERROR] Not found: {single_file}")
            return
    else:
        if not prep_area.is_dir():
            print(f"[ERROR] Prep area not found: {prep_area}")
            return
        files = sorted(f for f in prep_area.rglob("*") if f.is_file() and f.name != ".gitkeep")

    if not files:
        print("[INFO] No files to process.")
        return

    normalized_dir.mkdir(parents=True, exist_ok=True)
    stats: dict[str, Any] = {"processed": 0, "written": 0, "failed": 0, "formats": {}, "outputs": []}

    print("═══ OMEGA ENGINE — NORMALIZER ═══\n")
    print(f"[Normalizer] {len(files)} file(s) in {scan_root}")
    print(f"[Normalizer] Output -> {normalized_dir}")
    if dry_run:
        print("[Normalizer] *** DRY RUN ***")
    print()

    for path in files:
        md, fmt = _normalize_file(path, verbose=not quiet)
        stats["formats"][fmt] = stats["formats"].get(fmt, 0) + 1
        stats["processed"] += 1
        if md is None:
            stats["failed"] += 1
            if not quiet:
                print(f"  {'':>20}  -> FAILED ({fmt})")
            continue
        out_name = f"{uuid.uuid4().hex[:12]}.md"
        out_path = normalized_dir / out_name
        if dry_run:
            total_lines = md.count("\n") + 1
            print(f"  -> {out_name}  ({len(md):,} chars, {total_lines} lines)")
        else:
            out_path.write_text(md, encoding="utf-8")
            if not quiet:
                print(f"  {'':>20}  -> {out_name} ({len(md):,} chars)")
        stats["written"] += 1
        stats["outputs"].append(str(out_name))

    print(f"\n{'=' * 60}")
    print("[Normalizer] SUMMARY")
    print(f"  Processed: {stats['processed']} files")
    print(f"  Written:   {stats['written']} normalized markdown files")
    print(f"  Failed:    {stats['failed']}")
    print("  Formats detected:")
    for fmt, count in sorted(stats["formats"].items()):
        print(f"    {fmt}: {count}")
    print(f"{'=' * 60}")
