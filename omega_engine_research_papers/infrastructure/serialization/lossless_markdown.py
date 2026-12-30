"""Lossless Markdown Parser.

Preserves exact line numbers, code blocks, and YAML frontmatter delimiters.
"""

from __future__ import annotations

import re
from dataclasses import dataclass
from typing import Any, Dict, List, Tuple

import yaml


@dataclass(frozen=True)
class ParsedMarkdownDocument:
    """Document representation with extracted frontmatter and line-indexed sections."""

    frontmatter: Dict[str, Any]
    body_markdown: str
    headings: Tuple[Tuple[int, int, str], ...]  # (line_no, level, title)
    raw_lines: Tuple[str, ...]


class LosslessMarkdownParser:
    """Parses markdown files without mangling AST or character content."""

    @staticmethod
    def parse(content: str) -> ParsedMarkdownDocument:
        lines = tuple(content.splitlines(keepends=True))
        frontmatter: Dict[str, Any] = {}
        body_start = 0

        # Check for YAML frontmatter with whole-line delimiter
        if lines and lines[0].rstrip() == "---":
            end_idx = -1
            for i in range(1, len(lines)):
                if lines[i].rstrip() == "---":
                    end_idx = i
                    break
            if end_idx != -1:
                fm_text = "".join(lines[1:end_idx])
                try:
                    loaded = yaml.safe_load(fm_text)
                    if isinstance(loaded, dict):
                        frontmatter = loaded
                except Exception:
                    frontmatter = {}
                body_start = end_idx + 1

        body_lines = lines[body_start:]
        body_markdown = "".join(body_lines)

        # Extract headings with exact line numbers
        headings: List[Tuple[int, int, str]] = []
        heading_regex = re.compile(r"^(#{1,6})\s+(.+)$")
        for idx, line in enumerate(lines):
            m = heading_regex.match(line.rstrip())
            if m:
                level = len(m.group(1))
                title = m.group(2).strip()
                headings.append((idx + 1, level, title))

        return ParsedMarkdownDocument(
            frontmatter=frontmatter,
            body_markdown=body_markdown,
            headings=tuple(headings),
            raw_lines=lines,
        )
