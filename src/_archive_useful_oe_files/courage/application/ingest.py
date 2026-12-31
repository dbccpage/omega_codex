"""Parse raw knowledge files to JSONL and drain source directory.

Consolidates logic from external_knowledge_parser.py.
"""

import hashlib
import json
import os
import re
from datetime import datetime, timezone
from html.parser import HTMLParser
from pathlib import Path

from courage.config import Paths

_TEXT_EXT = frozenset({
    ".md", ".txt", ".html", ".htm", ".sql", ".csv", ".py",
    ".xml", ".json", ".yaml", ".yml", ".toml", ".cfg", ".ini",
    ".rst", ".tex", ".r", ".sh", ".bat", ".ps1", ".rb",
    ".java", ".c", ".cpp", ".h", ".hpp", ".cs", ".go", ".rs",
    ".ts", ".tsx", ".jsx", ".php",
})
_INGEST_MAX_RETRIES = 3


# ── HTML Stripping ────────────────────────────────────────────────


class _HTMLTextExtractor(HTMLParser):
    """Strip HTML tags, keep text content."""
    def __init__(self):
        super().__init__()
        self._pieces: list[str] = []
        self._skip = False

    def handle_starttag(self, tag, attrs):
        if tag in ("script", "style", "noscript"):
            self._skip = True

    def handle_endtag(self, tag):
        if tag in ("script", "style", "noscript"):
            self._skip = False

    def handle_data(self, data):
        if not self._skip:
            self._pieces.append(data)

    def get_text(self) -> str:
        return " ".join(self._pieces)


def _strip_html(html: str) -> str:
    extractor = _HTMLTextExtractor()
    try:
        extractor.feed(html)
        return extractor.get_text().strip()
    except Exception:
        text = re.sub(r'<[^>]+>', ' ', html)
        return re.sub(r'\s+', ' ', text).strip()


def _read_text_file(path: Path) -> str | None:
    for encoding in ("utf-8", "utf-8-sig", "latin-1", "cp1252"):
        try:
            text = path.read_text(encoding=encoding)
            return text.strip() if text.strip() else None
        except (UnicodeDecodeError, UnicodeError):
            continue
        except OSError:
            return None
    return None


# ── Chunking & Classification ─────────────────────────────────────


def _chunk_content(text: str, max_chars: int = 4000) -> list[str]:
    if len(text) <= max_chars:
        return [text]
    chunks: list[str] = []
    paragraphs = re.split(r'\n\s*\n', text)
    current = ""
    for para in paragraphs:
        para = para.strip()
        if not para:
            continue
        if len(current) + len(para) + 2 <= max_chars:
            current = f"{current}\n\n{para}" if current else para
        else:
            if current:
                chunks.append(current)
            if len(para) > max_chars:
                sentences = re.split(r'(?<=[.!?])\s+', para)
                sub = ""
                for sent in sentences:
                    if len(sub) + len(sent) + 1 <= max_chars:
                        sub = f"{sub} {sent}" if sub else sent
                    else:
                        if sub:
                            chunks.append(sub)
                        sub = sent[:max_chars] if len(sent) > max_chars else sent
                current = sub if sub else ""
            else:
                current = para
    if current:
        chunks.append(current)
    return chunks if chunks else [text[:max_chars]]


def _classify_domain(path: Path, raw_dir: Path, content: str) -> str:
    rel = str(path.relative_to(raw_dir)).replace("\\", "/").lower()
    name = path.stem.lower()
    if "qm" in rel or "quantum" in name:
        return "physics.quantum_mechanics"
    if "russian" in rel or "russian" in name:
        return "language.russian"
    if "csharp" in rel or "c#" in name:
        return "programming.csharp"
    if "python" in rel:
        return "programming.python"
    if "sql" in rel or path.suffix == ".sql":
        return "programming.sql"
    if "12.000" in rel or "mit" in rel:
        return "education.mit_ocw"
    if "math" in name or "algebra" in name or "categor" in name:
        return "mathematics"
    if "physic" in name or "thermo" in name:
        return "physics"
    if "buddha" in name or "bhagavan" in name or "religion" in name:
        return "philosophy.religion"
    if "adhd" in name or "ellis" in name or "psycho" in name:
        return "psychology"
    if "civil" in name or "politic" in name or "govern" in name:
        return "politics"
    if "ai" in name or "llm" in name or "machine" in name:
        return "artificial_intelligence"
    if "anomalon" in name or "lambda" in name or "meta" in name:
        return "anomalon.architecture"
    return "general"


def _parse_raw_file(path: Path) -> tuple[str | None, str]:
    ext = path.suffix.lower()
    if ext in _TEXT_EXT:
        content = _read_text_file(path)
        if content is None:
            return None, "unreadable"
        if ext in (".html", ".htm"):
            content = _strip_html(content)
            if not content:
                return None, "empty_after_strip"
            return content, "html"
        return content, ext.lstrip(".")
    if ext == ".pdf":
        try:
            import fitz
        except ImportError:
            return None, "pdf_no_fitz"
        try:
            doc = fitz.open(str(path))
            pages = [page.get_text("text").strip() for page in doc if page.get_text("text").strip()]
            doc.close()
            result = "\n\n".join(pages)
            return (result if result.strip() else None), "pdf"
        except Exception:
            return None, "pdf_extraction_failed"
    return None, f"unsupported_extension:{ext}"


# ── Command ───────────────────────────────────────────────────────


def run(root: Path, flags: list[str]) -> None:
    """Parse raw knowledge files to JSONL and drain source directory."""
    paths = Paths(root)
    raw_dir = paths.normalized_dir
    output_dir = paths.external_knowledge_dir

    dry_run = "--dry-run" in flags
    quiet = "--quiet" in flags

    if not raw_dir.is_dir():
        print(f"[ERROR] Raw source directory does not exist: {raw_dir}")
        return

    output_dir.mkdir(parents=True, exist_ok=True)

    all_files = sorted(f for f in raw_dir.rglob("*") if f.is_file() and f.name != ".gitkeep")

    print("═══ OMEGA ENGINE — INGEST ═══\n")
    print(f"[Ingest] Found {len(all_files)} files in {raw_dir}")
    print(f"[Ingest] Output → {output_dir}")
    if dry_run:
        print("[Ingest] *** DRY RUN — no files will be written or deleted ***")
    print()

    stats = {"parsed": 0, "deleted": 0, "entries_written": 0, "errors": [], "domains": {}}
    domain_entries: dict[str, list[dict]] = {}

    for path in all_files:
        rel = path.relative_to(raw_dir)
        content = None
        fmt = ""
        for attempt in range(1, _INGEST_MAX_RETRIES + 1):
            content, fmt = _parse_raw_file(path)
            if content is not None:
                break
            if attempt < _INGEST_MAX_RETRIES and not quiet:
                print(f"  ⟳ RETRY {attempt}/{_INGEST_MAX_RETRIES}  {rel}  ({fmt})")

        if content is None:
            if not quiet:
                print(f"  ✗ DELETE  {rel}  ({fmt}, {_INGEST_MAX_RETRIES} attempts failed)")
            stats["deleted"] += 1
            if not dry_run:
                try:
                    path.unlink()
                except OSError as e:
                    stats["errors"].append(f"delete_failed:{path.name}:{e}")
            continue

        chunks = _chunk_content(content)
        domain = _classify_domain(path, raw_dir, content)
        if not quiet:
            print(f"  ✓ PARSED  {rel}  ({fmt}, {len(content)} chars, {len(chunks)} chunks → {domain})")

        stats["parsed"] += 1
        stats["domains"][domain] = stats["domains"].get(domain, 0) + 1

        for i, chunk in enumerate(chunks):
            content_hash = hashlib.sha256(chunk.encode("utf-8")).hexdigest()[:16]
            entry = {
                "uid": f"ext_{content_hash}_{i}",
                "source_file": str(path.relative_to(raw_dir)).replace("\\", "/"),
                "source_format": fmt,
                "domain": domain,
                "chunk_index": i,
                "total_chunks": len(chunks),
                "content": chunk,
                "char_count": len(chunk),
                "ingested_at": datetime.now(timezone.utc).isoformat(),
            }
            domain_entries.setdefault(domain, []).append(entry)
            stats["entries_written"] += 1

        if not dry_run:
            try:
                path.unlink()
            except OSError as e:
                stats["errors"].append(f"post_parse_delete_failed:{path.name}:{e}")

    # Write JSONL output files
    if not dry_run:
        for domain, entries in domain_entries.items():
            safe_name = domain.replace(".", "_").replace("/", "_")
            out_path = output_dir / f"ext_{safe_name}.jsonl"
            with open(out_path, "w", encoding="utf-8") as f:
                for entry in entries:
                    f.write(json.dumps(entry, ensure_ascii=False) + "\n")
            if not quiet:
                print(f"\n  → Wrote {len(entries)} entries to {out_path.name}")

    # Clean up empty directories
    if not dry_run:
        for dirpath, _dirnames, _filenames in os.walk(str(raw_dir), topdown=False):
            dp = Path(dirpath)
            if dp == raw_dir:
                continue
            remaining = [f for f in dp.iterdir() if f.name != ".gitkeep"]
            if not remaining:
                for f in dp.iterdir():
                    f.unlink()
                try:
                    dp.rmdir()
                except OSError:
                    pass

    print(f"\n{'='*60}")
    print("[Ingest] SUMMARY")
    print(f"  Parsed:  {stats['parsed']} files → {stats['entries_written']} JSONL entries")
    print(f"  Failed:  {stats['deleted']} unparseable files (deleted)")
    print(f"  Total:   {stats['parsed'] + stats['deleted']} files processed")
    print(f"  Domains: {len(stats['domains'])}")
    for d, c in sorted(stats["domains"].items()):
        print(f"    {d}: {c} files")
    if stats["errors"]:
        print(f"  Errors:  {len(stats['errors'])}")
        for e in stats["errors"]:
            print(f"    {e}")
    print(f"{'='*60}")
