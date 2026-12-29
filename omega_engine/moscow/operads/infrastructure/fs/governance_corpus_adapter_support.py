from __future__ import annotations

import hashlib
from pathlib import Path
from omega_engine_operating_system.adapters.intelligence_custody.ic_routing import intelligence_path
from ...application.governance_digest.textops import sha256_text
from ...application.ports.governance_corpus_port import GovernanceCorpusPort
from ...domain.governance_digest.records import (
    REQUIRED_FRONTMATTER,
    GovernanceCorpus,
    IndexedFile,
    PatternDoc,
    TextDoc,
)

_PATTERN_NAMES = ("AP_", "HP_")
_READ_SUFFIXES = {".json", ".jsonl", ".md"}
_LESSON_OR_AUDIT = ("verdict", "decisive_blockers", "failed_claim", "source_path")


def _read(path: Path) -> str:
    with path.open(encoding="utf-8", newline="") as handle:
        return handle.read()


def _hash_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def _frontmatter(text: str) -> tuple[dict[str, str], str]:
    if not text.startswith("---"):
        return ({}, text)
    end = text.find("\n---", 3)
    if end == -1:
        return ({}, text)
    raw = text[3:end]
    body = text[end + 4 :]
    fields: dict[str, str] = {}
    for line in raw.splitlines():
        if ":" not in line or line.startswith(" "):
            continue
        key, value = line.split(":", 1)
        fields[key.strip()] = value.strip().strip('"').strip("'")
    return (fields, body.lstrip("\n"))


def _detection(body: str) -> str:
    marker = "## Detection Signature"
    start = body.find(marker)
    if start == -1:
        return ""
    rest = body[start + len(marker) :]
    next_heading = rest.find("\n## ")
    chunk = rest if next_heading == -1 else rest[:next_heading]
    return chunk.strip()


def _applicability(value: str) -> tuple[str, ...]:
    if not value:
        return ()
    inner = value.strip().strip("[]")
    if not inner:
        return ()
    return tuple((part.strip().strip('"').strip("'") for part in inner.split(",") if part.strip()))
