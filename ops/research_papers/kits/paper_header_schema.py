"""Deterministic, strictly typed paper header normal form and validator.

Canonical Locus: coda_atlas/_kits/paper_header_schema.py
AuthorityEffect: None.

A monograph file opens with four centered lines, and nothing else before Abstract:
  1. title
  2. author
  3. date (ISO 8601 YYYY-MM-DD)
  4. version (semantic version X.Y.Z, written as "Version X.Y.Z")

A subtitle, when the manuscript has one, is the single extra centered line
between title and author. The next section is Abstract.
"""

from __future__ import annotations

import argparse
import re
import sys
from pathlib import Path
from typing import Any, Dict, List, Optional, Tuple

from pydantic import BaseModel, ConfigDict, Field, ValidationError, field_validator


class PaperHeader(BaseModel):
    """Deterministic, strictly typed paper header normal form.

    The rendered monograph header is four centered lines: title, author, date,
    and version. Subtitle is the one optional line between title and author.
    License, status, and authority text are not header lines.

    extra='forbid': Any extraneous fields are strictly rejected.
    """

    model_config = ConfigDict(extra="forbid", frozen=True)

    title: str = Field(..., min_length=1, description="Canonical paper title")
    subtitle: Optional[str] = Field(default=None, description="Optional descriptive subtitle")
    author: str = Field(default="Jeremy H. Carroll", min_length=1, description="Canonical author")
    date: str = Field(
        ...,
        pattern=r"^\d{4}-\d{2}-\d{2}$",
        description="ISO 8601 publication date (YYYY-MM-DD)",
    )
    version: str = Field(
        ...,
        pattern=r"^\d+\.\d+\.\d+",
        description="Semantic version string (e.g. 1.0.0, 6.9.14)",
    )
    license: Optional[str] = Field(
        default=None,
        description="Rights grant recorded outside the monograph header",
    )

    @field_validator("title", "author", "license", mode="before")
    @classmethod
    def strip_whitespace(cls, v: Any) -> Any:
        if isinstance(v, str):
            return v.strip()
        return v

    @field_validator("subtitle", mode="before")
    @classmethod
    def strip_subtitle(cls, v: Any) -> Any:
        if isinstance(v, str):
            stripped = v.strip()
            return stripped if stripped else None
        return v


_CENTERED_LINE = re.compile(
    r"^<div\s+align=[\"']center[\"']>(.+)</div>\s*$",
    re.IGNORECASE,
)
_FOUR_LINE_ERROR = (
    "Monograph header must be four centered lines: Title, Author, Date, Version. "
    "A subtitle is the one extra centered line between Title and Author. "
    "The next section is Abstract."
)


def _centered(inner: str) -> str:
    return f'<div align="center">{inner}</div>'


def render_markdown_header(header: PaperHeader) -> str:
    """Render four centered lines, plus one subtitle line when the header has one."""
    lines = [_centered(f"# {header.title}")]
    if header.subtitle:
        lines.append(_centered(header.subtitle))
    lines.extend([
        _centered(header.author),
        _centered(header.date),
        _centered(f"Version {header.version}"),
    ])
    return "\n".join(lines)


def render_latex_header(header: PaperHeader) -> str:
    """Render the same rows in a center environment, without maketitle or a rule."""
    rows = [f"{{\\LARGE\\bfseries {header.title} \\par}}"]
    if header.subtitle:
        rows.append(f"{{\\large {header.subtitle} \\par}}")
    rows.extend([
        f"{header.author}\\par",
        f"{header.date}\\par",
        f"Version {header.version}\\par",
    ])
    return "\\begin{center}\n" + "\n".join(rows) + "\n\\end{center}\n"


def extract_header_block(markdown_text: str) -> Tuple[str, str]:
    """Split markdown text into (header_raw_block, remaining_body).

    Recognizes:
      1. <div align="center">...</div>
      2. <center>...</center>
      3. Top lines before first horizontal rule (---) or before first section (## ...)
    """
    text = markdown_text.lstrip()
    lines = text.splitlines()
    if lines and _CENTERED_LINE.match(lines[0]):
        index = 0
        while index < len(lines) and _CENTERED_LINE.match(lines[index]):
            index += 1
        header_block = "\n".join(lines[:index])
        remaining = "\n".join(lines[index:]).lstrip()
        if remaining.startswith("---"):
            remaining = re.sub(r"^---\s*", "", remaining, count=1)
        return header_block, remaining

    # Case 1: Centered div block
    div_match = re.match(r"(<div\s+align=[\"']center[\"']>.*?</div>)", text, re.DOTALL | re.IGNORECASE)
    if div_match:
        header_block = div_match.group(1)
        remaining = text[div_match.end():].lstrip()
        # If followed immediately by a horizontal rule, strip the separator rule
        if remaining.startswith("---"):
            remaining = re.sub(r"^---\s*", "", remaining)
        return header_block, remaining

    # Case 2: <center> block
    center_match = re.match(r"(<center>.*?</center>)", text, re.DOTALL | re.IGNORECASE)
    if center_match:
        header_block = center_match.group(1)
        remaining = text[center_match.end():].lstrip()
        if remaining.startswith("---"):
            remaining = re.sub(r"^---\s*", "", remaining)
        return header_block, remaining

    # Case 3: Markdown block before first '---' or first main section (e.g. ## Abstract, ## Introduction, > blockquote)
    lines = text.splitlines()
    header_lines: List[str] = []
    body_idx = len(lines)

    for i, line in enumerate(lines):
        stripped = line.strip()
        if stripped == "---":
            body_idx = i + 1
            break
        # If it's a section header (not a subtitle), or blockquote note, stop
        if re.match(r"^##\s+(?:Abstract|Introduction|CODA|Vocabulary|Table\s+of\s+Contents|Background|Executive)\b", stripped, re.IGNORECASE) or stripped.startswith("> "):
            body_idx = i
            break
        header_lines.append(line)

    header_block = "\n".join(header_lines)
    remaining = "\n".join(lines[body_idx:]).lstrip()
    return header_block, remaining


def parse_paper_header(markdown_text: str, strict: bool = True) -> Tuple[PaperHeader, str]:
    """Parse and validate PaperHeader from paper markdown text.

    Args:
        markdown_text: Full markdown text of the paper.
        strict: If True, the header must be the four-line centered form and the
                next section must be Abstract. If False, a legacy labeled header
                is still read and extra fields are stripped.

    Returns:
        (PaperHeader, remaining_body)
    """
    raw_header, remaining_body = extract_header_block(markdown_text)
    centered_lines = [line for line in raw_header.splitlines() if line.strip()]
    if centered_lines and all(_CENTERED_LINE.match(line) for line in centered_lines):
        return _header_from_centered_lines(centered_lines, remaining_body, strict)
    if strict:
        raise ValueError(_FOUR_LINE_ERROR)

    # Clean container tags if present
    content = re.sub(r"</?(?:div|center)[^>]*>", "", raw_header, flags=re.IGNORECASE).strip()

    # Extract Title (H1)
    title_match = re.search(r"^#\s+(.+)$", content, re.M)
    if not title_match:
        raise ValueError("Missing mandatory title (# Title) in paper header block")
    title = title_match.group(1).strip()

    # Remove title line from content to avoid false matches
    content_no_title = content[:title_match.start()] + content[title_match.end():]

    # Look for Subtitle (either ### Subtitle, ## Subtitle, or Subtitle: ...)
    subtitle: Optional[str] = None
    sub_h_match = re.search(r"^#{2,3}\s+(.+)$", content_no_title, re.M)
    if sub_h_match:
        subtitle = sub_h_match.group(1).strip()
        content_no_title = content_no_title[:sub_h_match.start()] + content_no_title[sub_h_match.end():]
    else:
        sub_kv_match = re.search(r"^(?:\*+|\b)Subtitle(?:\*+|\b)?:?\s*(.+)$", content_no_title, re.M | re.IGNORECASE)
        if sub_kv_match:
            subtitle = sub_kv_match.group(1).strip()
            content_no_title = content_no_title[:sub_kv_match.start()] + content_no_title[sub_kv_match.end():]

    # Clean markdown italics/bold from subtitle if wrapped
    if subtitle:
        subtitle = re.sub(r"^\*+|\*+$", "", subtitle).strip()

    # Helper to extract key-value lines
    def extract_field(field_names: List[str]) -> Optional[str]:
        pattern = r"^(?:\*+|\b)(?:" + "|".join(re.escape(n) for n in field_names) + r")(?:\*+|\b)?:?\s*(.+)$"
        match = re.search(pattern, content_no_title, re.M | re.IGNORECASE)
        if match:
            val = match.group(1).strip()
            val = re.sub(r"^\*+|\*+$", "", val).strip()
            # Strip markdown link if wrapped: [Name](url) -> Name
            link_match = re.match(r"^\[([^\]]+)\]\([^\)]+\)$", val)
            if link_match:
                val = link_match.group(1).strip()
            return val
        return None

    author = extract_field(["Author", "Authors"]) or "Jeremy H. Carroll"
    date_val = extract_field(["Date", "Publication Date"])
    version_val = extract_field(["Version", "Release"])
    license_val = extract_field(["License", "Rights"])

    # If version not found in direct field, try extracting from status e.g. Pre-Print (v6.9.14)
    if not version_val:
        status_match = re.search(r"\bv?(\d+\.\d+\.\d+)\b", content_no_title)
        if status_match:
            version_val = status_match.group(1)

    # Detect forbidden extra fields
    extra_field_patterns = [
        ("status", r"^(?:\*+|\b)Status(?:\*+|\b)?:?\s*(.+)$"),
        ("authority_effect", r"^(?:\*+|\b)AuthorityEffect(?:\*+|\b)?:?\s*(.+)$"),
        ("affiliation", r"^(?:\*+|\b)Affiliation(?:\*+|\b)?:?\s*(.+)$"),
        ("notes", r"^(?:\*+|\b)Note(?:\*+|\b)?:?\s*(.+)$"),
    ]
    detected_extras = []
    for name, pat in extra_field_patterns:
        if re.search(pat, content_no_title, re.M | re.IGNORECASE):
            detected_extras.append(name)

    if strict and detected_extras:
        raise ValueError(
            f"Paper header contains forbidden extra fields: {', '.join(detected_extras)}. "
            + _FOUR_LINE_ERROR
        )

    # Check for missing required fields
    missing = []
    if not date_val:
        missing.append("Date")
    if not version_val:
        missing.append("Version")
    if missing:
        raise ValueError(f"Paper header missing mandatory field(s): {', '.join(missing)}")

    # Validate ISO date format YYYY-MM-DD
    date_match = re.search(r"\b(\d{4}-\d{2}-\d{2})\b", date_val or "")
    if date_match:
        date_clean = date_match.group(1)
    else:
        raise ValueError(f"Invalid date format '{date_val}'; must be ISO 8601 YYYY-MM-DD")

    # Validate semantic version
    version_match = re.search(r"\b(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)\b", version_val or "")
    if version_match:
        version_clean = version_match.group(1)
    else:
        raise ValueError(f"Invalid version format '{version_val}'; must be semantic version X.Y.Z")

    header_data = {
        "title": title,
        "subtitle": subtitle,
        "author": author,
        "date": date_clean,
        "version": version_clean,
        "license": license_val,
    }

    header = PaperHeader(**header_data)
    return header, remaining_body


def _header_from_centered_lines(
    centered_lines: List[str],
    remaining_body: str,
    strict: bool,
) -> Tuple[PaperHeader, str]:
    """Read the four-line centered header. Five lines means a subtitle is present."""
    inners = []
    for line in centered_lines:
        match = _CENTERED_LINE.match(line)
        if match is None:
            raise ValueError(_FOUR_LINE_ERROR)
        inners.append(match.group(1).strip())
    if len(inners) not in (4, 5):
        raise ValueError(_FOUR_LINE_ERROR)
    title_match = re.match(r"^#\s+(.+)$", inners[0])
    if title_match is None or not title_match.group(1).strip():
        raise ValueError("First centered line must be the title (# Title)")
    if len(inners) == 5:
        subtitle, author, date_line, version_line = inners[1], inners[2], inners[3], inners[4]
        if subtitle.startswith("#"):
            raise ValueError("Subtitle line must be the subtitle text")
    else:
        subtitle, author, date_line, version_line = None, inners[1], inners[2], inners[3]
    if not author or author.startswith("#") or ":" in author:
        raise ValueError("Author line must be the author name")
    if not re.fullmatch(r"\d{4}-\d{2}-\d{2}", date_line):
        raise ValueError(f"Invalid date format '{date_line}'; must be ISO 8601 YYYY-MM-DD")
    version_match = re.fullmatch(r"Version\s+(\d+\.\d+\.\d+(?:-[A-Za-z0-9.]+)?)", version_line)
    if version_match is None:
        raise ValueError(f"Invalid version format '{version_line}'; must be Version X.Y.Z")
    if strict and not re.match(r"^##\s+Abstract\b", remaining_body.lstrip()):
        raise ValueError('The section after Version must be "## Abstract"')
    header = PaperHeader(
        title=title_match.group(1).strip(),
        subtitle=subtitle,
        author=author,
        date=date_line,
        version=version_match.group(1),
    )
    return header, remaining_body


def normalize_paper_markdown(markdown_text: str, strict: bool = False) -> str:
    """Normalize paper markdown text so that the header is in canonical centered format.

    Parses the header, creates a canonical centered markdown block, and re-attaches
    the remaining body.
    """
    header, remaining_body = parse_paper_header(markdown_text, strict=strict)
    canonical_header_md = render_markdown_header(header)
    return canonical_header_md + "\n\n" + remaining_body


def main() -> int:
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    if hasattr(sys.stderr, "reconfigure"):
        sys.stderr.reconfigure(encoding="utf-8")

    parser = argparse.ArgumentParser(description="Validate or normalize paper header blocks.")
    subparsers = parser.add_subparsers(dest="subcommand", required=True)

    check_p = subparsers.add_parser("check", help="Check that a paper markdown header is compliant.")
    check_p.add_argument("path", type=Path, help="Path to paper markdown file")
    check_p.add_argument("--strict", action="store_true", default=True, help="Reject extra fields")

    norm_p = subparsers.add_parser("normalize", help="Normalize paper header in-place or to stdout.")
    norm_p.add_argument("path", type=Path, help="Path to paper markdown file")
    norm_p.add_argument("--in-place", action="store_true", help="Write changes back to file")

    args = parser.parse_args()

    if not args.path.is_file():
        print(f"ERROR: File not found: {args.path}", file=sys.stderr)
        return 1

    text = args.path.read_text(encoding="utf-8")

    if args.subcommand == "check":
        try:
            header, _ = parse_paper_header(text, strict=args.strict)
            print(f"PASS: {args.path.name} header is valid:")
            print(f"  Title:    {header.title}")
            print(f"  Subtitle: {header.subtitle}")
            print(f"  Author:   {header.author}")
            print(f"  Date:     {header.date}")
            print(f"  Version:  {header.version}")
            return 0
        except Exception as exc:
            print(f"FAIL: {args.path.name} header validation error:\n  {exc}", file=sys.stderr)
            return 1

    elif args.subcommand == "normalize":
        try:
            normalized = normalize_paper_markdown(text, strict=False)
            if args.in_place:
                args.path.write_text(normalized, encoding="utf-8")
                print(f"UPDATED: Normalized header written to {args.path}")
            else:
                print(normalized)
            return 0
        except Exception as exc:
            print(f"ERROR: Failed to normalize {args.path.name}:\n  {exc}", file=sys.stderr)
            return 1

    return 0


if __name__ == "__main__":
    sys.exit(main())
