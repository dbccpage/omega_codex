"""Pandoc and XeLaTeX build rules and the text probes they share with the build pipeline. AuthorityEffect: None.

Each class is a shell keyed by rule id; the Rust host decides the rule
(`omega_symbol_game_runtime::paper_rules`).
"""

from __future__ import annotations

from typing import Any, Dict, List, Tuple

from .base_rule import NativePaperRule
from .ports import paper_rules_port


class PandocSingleBackslashMathRule(NativePaperRule):
    RULE_ID = "R_PANDOC_SINGLE_BACKSLASH_MATH"


class ProseBackslashControlSequenceRule(NativePaperRule):
    RULE_ID = "R_MD_PROSE_BACKSLASH"


class TexLogMissingGlyphRule(NativePaperRule):
    RULE_ID = "R_TEX_MISSING_GLYPHS"


class MarkdownUnorderedListStyleRule(NativePaperRule):
    RULE_ID = "R_MD_UL_STYLE_DASH"



def _probe(name: str, **fields: Any) -> Any:
    return paper_rules_port().probe({"probe": name, **fields})


def _pairs(rows: Any) -> List[Tuple[Any, Any]]:
    return [(row[0], row[1]) for row in rows]


def strip_non_prose(markdown: str) -> str:
    """The Markdown with code, math, raw TeX environments and link targets blanked."""
    return str(_probe("strip_non_prose", text=markdown))


def find_single_backslash_math(markdown: str) -> List[int]:
    """Line numbers of ``\\( ... \\)`` spans that contain TeX math commands."""
    return [int(line) for line in _probe("find_single_backslash_math", text=markdown)]


def pandoc_reader_specs(script_text: str) -> List[Tuple[str, bool]]:
    """Each Markdown reader spec in a build script, with whether single-backslash math is on."""
    return _pairs(_probe("pandoc_reader_specs", text=script_text))


def find_glued_control_sequences(markdown: str) -> List[Tuple[int, str]]:
    """``(line, command)`` for each backslash command glued to a preceding word in prose."""
    return _pairs(_probe("find_glued_control_sequences", text=markdown))


def parse_missing_glyphs(tex_log: str) -> Dict[str, int]:
    """Glyph -> occurrence count for every ``Missing character`` line in a XeLaTeX log."""
    return dict(_probe("parse_missing_glyphs", text=tex_log)["counts"])


def describe_missing_glyphs(counts: Dict[str, int]) -> str:
    """One-line summary of missing glyphs, with suggested preamble mappings where known."""
    return str(_probe("describe_missing_glyphs", counts=dict(counts)))


def find_asterisk_list_items(text: str) -> List[Tuple[int, str]]:
    """1-indexed ``(line, snippet)`` for asterisk list items that violate MD004."""
    return _pairs(_probe("find_asterisk_list_items", text=text))


def find_md004_suppressions(text: str) -> List[Tuple[int, str]]:
    """1-indexed ``(line, snippet)`` for markdownlint MD004 suppressions."""
    return _pairs(_probe("find_md004_suppressions", text=text))


_CONSTANTS = {
    "CANONICAL_PANDOC_MARKDOWN_READER": "canonical_pandoc_markdown_reader",
    "SINGLE_BACKSLASH_MATH_EXTENSION": "single_backslash_math_extension",
}


def __getattr__(name: str) -> str:
    """Reader constants come from the native catalog, so they cannot drift."""
    key = _CONSTANTS.get(name)
    if key is None:
        raise AttributeError(name)
    return str(paper_rules_port().catalog()["constants"][key])


__all__ = [
    "describe_missing_glyphs",
    "find_asterisk_list_items",
    "find_glued_control_sequences",
    "find_md004_suppressions",
    "find_single_backslash_math",
    "pandoc_reader_specs",
    "parse_missing_glyphs",
    "strip_non_prose",
    "PandocSingleBackslashMathRule",
    "ProseBackslashControlSequenceRule",
    "TexLogMissingGlyphRule",
    "MarkdownUnorderedListStyleRule",
]
