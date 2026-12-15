"""Extract a structural math skeleton from markdown/LaTeX paper text.

Captures headings, display/inline math, common theorem-like environments,
and claim-ledger table rows. Does not prove, rank, or mint authority.

AuthorityEffect: None.
"""

from __future__ import annotations

import re
from dataclasses import asdict, dataclass
from pathlib import Path
from typing import Any, List, Sequence

from omega_engine_woland.domain.ports import (
    SourceFileReaderPort,
    get_source_file_reader_port,
)

# File types admitted for package walk
_TEXT_SUFFIXES = frozenset({".md", ".tex", ".ltx", ".sty"})
_SKIP_DIR_NAMES = frozenset(
    {
        ".git",
        ".venv",
        "venv",
        "__pycache__",
        "node_modules",
        "target",
        ".mypy_cache",
        ".pytest_cache",
        "exports",
        ".oears_store",
    }
)

_HEADING_RE = re.compile(r"^(#{1,6})\s+(.+?)\s*$", re.MULTILINE)
_DISPLAY_DOLLAR_RE = re.compile(r"\$\$(.+?)\$\$", re.DOTALL)
_BRACKET_RE = re.compile(r"\\\[(.+?)\\\]", re.DOTALL)
_PAREN_RE = re.compile(r"\\\((.+?)\\\)", re.DOTALL)
# inline $...$ not starting $$ — non-greedy, single line preferred but allow \n
_INLINE_DOLLAR_RE = re.compile(r"(?<!\$)\$(?!\$)([^\$\n]+?)\$(?!\$)")
_ENV_RE = re.compile(
    r"\\begin\{(equation\*?|align\*?|gather\*?|multline\*?|"
    r"theorem|lemma|proposition|definition|corollary|remark|"
    r"proof|axiom|conjecture)\}(.*?)\\end\{\1\}",
    re.DOTALL | re.IGNORECASE,
)
# Claim-ledger style rows: | C1 | ... | or | CLAIM-FOC-001 | ...
_CLAIM_ROW_RE = re.compile(
    r"^\|\s*([A-Za-z][A-Za-z0-9_\-]{0,48})\s*\|([^\n]*)$",
    re.MULTILINE,
)
_CLAIM_HEADER_HINT = re.compile(r"claim|status|id", re.IGNORECASE)


@dataclass(frozen=True)
class SkeletonNode:
    """One skeleton atom (heading, math, env, or claim row)."""

    kind: str
    text: str
    line_start: int
    line_end: int
    path: str = ""
    order_index: int = 0
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("authority_effect must be None")

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


def _line_of(text: str, offset: int) -> int:
    """1-based line number for a byte/char offset into text."""
    if offset <= 0:
        return 1
    return text.count("\n", 0, offset) + 1


def _span_lines(text: str, start: int, end: int) -> tuple[int, int]:
    return _line_of(text, start), _line_of(text, max(start, end - 1))


def extract_math_skeleton(
    text: str,
    *,
    source_path: str = "",
) -> List[SkeletonNode]:
    """
    Extract ordered skeleton nodes from one document body.

    Deterministic: same text always yields the same kinds/order for the
    primary structural scan (headings then envs then display math then
    inline then claim rows, each group document-order, then merged by
    line_start).
    """
    raw: list[SkeletonNode] = []

    for m in _HEADING_RE.finditer(text):
        level = len(m.group(1))
        title = m.group(2).strip()
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind=f"heading_h{level}",
                text=title,
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    for m in _ENV_RE.finditer(text):
        env = m.group(1).lower()
        body = (m.group(2) or "").strip()
        # collapse internal whitespace for storage budget
        compact = re.sub(r"\s+", " ", body)[:2000]
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind=f"env_{env}",
                text=compact,
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    for m in _DISPLAY_DOLLAR_RE.finditer(text):
        body = m.group(1).strip()
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind="math_display",
                text=body[:2000],
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    for m in _BRACKET_RE.finditer(text):
        body = m.group(1).strip()
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind="math_display",
                text=body[:2000],
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    for m in _PAREN_RE.finditer(text):
        body = m.group(1).strip()
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind="math_inline",
                text=body[:500],
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    for m in _INLINE_DOLLAR_RE.finditer(text):
        body = m.group(1).strip()
        if not body:
            continue
        ls, le = _span_lines(text, m.start(), m.end())
        raw.append(
            SkeletonNode(
                kind="math_inline",
                text=body[:500],
                line_start=ls,
                line_end=le,
                path=source_path,
            )
        )

    # Claim rows: only if table header nearby suggests a claim ledger
    claim_mode = bool(_CLAIM_HEADER_HINT.search(text[:2000]))
    if claim_mode:
        for m in _CLAIM_ROW_RE.finditer(text):
            cid = m.group(1).strip()
            # skip pure separator rows and markdown alignment
            if set(cid) <= {"-", ":"} or cid.lower() in {"id", "claim", "status"}:
                continue
            rest = (m.group(2) or "").strip()
            ls, le = _span_lines(text, m.start(), m.end())
            raw.append(
                SkeletonNode(
                    kind="claim_row",
                    text=f"{cid}|{rest}"[:500],
                    line_start=ls,
                    line_end=le,
                    path=source_path,
                )
            )

    # Sort by document position, then kind for stable ties
    raw.sort(key=lambda n: (n.line_start, n.line_end, n.kind, n.text))
    # Dedup identical kind+text+line_start (e.g. $$ also matched as \[ if both present — rare)
    seen: set[tuple[str, str, int]] = set()
    out: list[SkeletonNode] = []
    for i, n in enumerate(raw):
        key = (n.kind, n.text, n.line_start)
        if key in seen:
            continue
        seen.add(key)
        out.append(
            SkeletonNode(
                kind=n.kind,
                text=n.text,
                line_start=n.line_start,
                line_end=n.line_end,
                path=n.path,
                order_index=len(out),
            )
        )
    return out


def extract_package_skeleton(
    paper_root: Path | str,
    *,
    source_reader: SourceFileReaderPort | None = None,
) -> List[SkeletonNode]:
    """Walk a paper package and extract skeleton from .md/.tex files."""
    root = Path(paper_root).resolve()
    if not root.is_dir():
        raise ValueError(f"not a directory: {root}")
    reader = source_reader or get_source_file_reader_port()
    nodes: list[SkeletonNode] = []
    for rel, text in reader.load_package_text_files(
        root,
        suffixes=_TEXT_SUFFIXES,
        skip_dir_names=_SKIP_DIR_NAMES,
    ):
        for n in extract_math_skeleton(text, source_path=rel):
            nodes.append(
                SkeletonNode(
                    kind=n.kind,
                    text=n.text,
                    line_start=n.line_start,
                    line_end=n.line_end,
                    path=rel,
                    order_index=len(nodes),
                )
            )
    return nodes


def skeleton_summary(nodes: Sequence[SkeletonNode]) -> dict[str, Any]:
    """Counts by kind — diagnostic only."""
    counts: dict[str, int] = {}
    for n in nodes:
        counts[n.kind] = counts.get(n.kind, 0) + 1
    return {
        "total_nodes": len(nodes),
        "by_kind": dict(sorted(counts.items())),
        "authority_effect": "None",
        "claims_global_green": False,
    }
