"""Markdown structure, links, visuals, and style validation. AuthorityEffect: None."""

from __future__ import annotations

import json
import re
import unicodedata
from collections import defaultdict
from pathlib import Path
from typing import Any
from urllib.parse import unquote, urlsplit

from .domain import (
    HEADING_RE,
    HTML_ANCHOR_RE,
    HTML_IMAGE_RE,
    IMAGE_LINK_RE,
    INLINE_LINK_RE,
    MARKDOWN_SUFFIXES,
    Findings,
    absolute_repo_path,
)

# ==============================================================================
# Markdown Constants (review table: MARKDOWN_CONSTANTS)
# ==============================================================================

MARKDOWNLINT_CONFIG_FILE = ".markdownlint.json"
MARKDOWNLINT_DEFAULT_KEY = "default"
RULE_MD009 = "MD009"
RULE_MD010 = "MD010"
RULE_MD024 = "MD024"

SPECIAL_LINK_SCHEMES = ("#", "mailto:", "data:", "javascript:")
CODE_FENCE_PATTERN = r"^\s*(```|~~~)"
MERMAID_FENCE_PATTERN = r"^\s*```mermaid\s*$"
VISUAL_DESCRIPTION_PATTERN = r"(?:visual|diagram|figure) description\s*:"

GENERIC_VISUAL_TERMS = frozenset({
    "image",
    "diagram",
    "figure",
    "screenshot",
    "graphic",
})
MIN_VISUAL_TEXT_LENGTH = 8
MAX_TRAILING_SPACES = 2

MSG_BROKEN_LINK = "Broken local link in {path}: {target}"
MSG_NON_UTF8_TARGET = "Cannot check non-UTF-8 anchor target in {path}: {target}"
MSG_BROKEN_ANCHOR = "Broken anchor in {path}: {target}"
MSG_IMAGE_ALT_NEEDED = "Image in {path} needs descriptive alt text"
MSG_IMAGE_DESC_NEEDED = "Image in {path} needs an adjacent visual description"
MSG_HTML_IMAGE_ALT_NEEDED = "HTML image in {path} needs descriptive alt text"
MSG_MERMAID_DESC_NEEDED = "Mermaid diagram in {path} needs an adjacent visual description"
MSG_MD009 = "Markdownlint MD009 in {path}:{line} (more than two trailing spaces)"
MSG_MD010 = "Markdownlint MD010 in {path}:{line} (tab outside code fence)"
MSG_MD024 = "Markdownlint MD024 in {path}:{line} (duplicate heading)"

MARKDOWN_CONSTANTS: dict[str, Any] = {
    "markdownlint_config_file": MARKDOWNLINT_CONFIG_FILE,
    "markdownlint_default_key": MARKDOWNLINT_DEFAULT_KEY,
    "rule_md009": RULE_MD009,
    "rule_md010": RULE_MD010,
    "rule_md024": RULE_MD024,
    "special_link_schemes": list(SPECIAL_LINK_SCHEMES),
    "code_fence_pattern": CODE_FENCE_PATTERN,
    "mermaid_fence_pattern": MERMAID_FENCE_PATTERN,
    "visual_description_pattern": VISUAL_DESCRIPTION_PATTERN,
    "generic_visual_terms": sorted(GENERIC_VISUAL_TERMS),
    "min_visual_text_length": MIN_VISUAL_TEXT_LENGTH,
    "max_trailing_spaces": MAX_TRAILING_SPACES,
    "msg_broken_link": MSG_BROKEN_LINK,
    "msg_non_utf8_target": MSG_NON_UTF8_TARGET,
    "msg_broken_anchor": MSG_BROKEN_ANCHOR,
    "msg_image_alt_needed": MSG_IMAGE_ALT_NEEDED,
    "msg_image_desc_needed": MSG_IMAGE_DESC_NEEDED,
    "msg_html_image_alt_needed": MSG_HTML_IMAGE_ALT_NEEDED,
    "msg_mermaid_desc_needed": MSG_MERMAID_DESC_NEEDED,
    "msg_md009": MSG_MD009,
    "msg_md010": MSG_MD010,
    "msg_md024": MSG_MD024,
}


# ---------------------------------------------------------------------------
# Markdown Validator Class
# ---------------------------------------------------------------------------


class MarkdownValidator:
    """Validates Markdown anchors, internal links, visual descriptions, and formatting."""

    def heading_anchors(self, text: str) -> set[str]:
        anchors: set[str] = set()
        anchors.update(match.group(2) for match in HTML_ANCHOR_RE.finditer(text))
        counts: defaultdict[str, int] = defaultdict(int)
        in_fence = False
        for line in text.splitlines():
            if re.match(CODE_FENCE_PATTERN, line):
                in_fence = not in_fence
                continue
            if in_fence:
                continue
            match = HEADING_RE.match(line)
            if not match:
                continue
            title = re.sub(r"[`*_~]", "", match.group(2)).strip().lower()
            title = unicodedata.normalize("NFKD", title)
            title = "".join(char for char in title if char.isalnum() or char in {" ", "-"})
            slug = re.sub(r"[\s-]+", "-", title).strip("-")
            occurrence = counts[slug]
            counts[slug] += 1
            anchors.add(slug if occurrence == 0 else f"{slug}-{occurrence}")
        return anchors

    def strip_code_fences(self, text: str) -> list[str]:
        result: list[str] = []
        in_fence = False
        for line in text.splitlines():
            if re.match(CODE_FENCE_PATTERN, line):
                in_fence = not in_fence
                result.append("")
            elif in_fence:
                result.append("")
            else:
                result.append(line)
        return result

    def resolve_local_link(
        self, repo_root: Path, source_path: str, raw_target: str
    ) -> tuple[Path | None, str | None]:
        target = raw_target.strip()
        if target.startswith("<") and target.endswith(">"):
            target = target[1:-1]
        target = re.split(r"\s+(?=[\"'])", target, maxsplit=1)[0]
        parsed = urlsplit(target)
        if (
            parsed.scheme
            or parsed.netloc
            or target.startswith(SPECIAL_LINK_SCHEMES)
        ):
            if target.startswith("#"):
                return absolute_repo_path(repo_root, source_path), unquote(target[1:])
            return None, None
        location = unquote(parsed.path)
        fragment = unquote(parsed.fragment) if parsed.fragment else None
        if not location:
            return absolute_repo_path(repo_root, source_path), fragment
        if location.startswith("/"):
            target_path = repo_root.joinpath(*location.lstrip("/").split("/"))
        else:
            target_path = absolute_repo_path(repo_root, source_path).parent.joinpath(
                *location.split("/")
            )
        return target_path.resolve(), fragment

    def check_links(self, repo_root: Path, source_path: str, text: str, findings: Findings) -> None:
        lines = self.strip_code_fences(text)
        visible = "\n".join(lines)
        for match in list(INLINE_LINK_RE.finditer(visible)) + list(IMAGE_LINK_RE.finditer(visible)):
            raw_target = match.group(1) if match.re is INLINE_LINK_RE else match.group(2)
            target_path, fragment = self.resolve_local_link(repo_root, source_path, raw_target)
            if target_path is None:
                continue
            if not target_path.exists() or not target_path.is_file():
                findings.error(MSG_BROKEN_LINK.format(path=source_path, target=raw_target))
                continue
            if fragment and target_path.suffix.lower() in MARKDOWN_SUFFIXES:
                try:
                    target_text = target_path.read_text(encoding="utf-8")
                except UnicodeDecodeError:
                    findings.error(MSG_NON_UTF8_TARGET.format(path=source_path, target=raw_target))
                    continue
                if fragment not in self.heading_anchors(target_text):
                    findings.error(MSG_BROKEN_ANCHOR.format(path=source_path, target=raw_target))

    def nontrivial_visual_text(self, value: str) -> bool:
        simplified = re.sub(r"\s+", " ", value.strip().lower())
        return len(simplified) >= MIN_VISUAL_TEXT_LENGTH and simplified not in GENERIC_VISUAL_TERMS

    def check_visual_descriptions(self, source_path: str, text: str, findings: Findings) -> None:
        lines = self.strip_code_fences(text)
        for index, line in enumerate(lines):
            for match in IMAGE_LINK_RE.finditer(line):
                alt = match.group(1)
                context = "\n".join(lines[max(0, index - 2) : min(len(lines), index + 3)]).lower()
                if not self.nontrivial_visual_text(alt):
                    findings.error(MSG_IMAGE_ALT_NEEDED.format(path=source_path))
                if not re.search(VISUAL_DESCRIPTION_PATTERN, context):
                    findings.error(MSG_IMAGE_DESC_NEEDED.format(path=source_path))
            for match in HTML_IMAGE_RE.finditer(line):
                if not self.nontrivial_visual_text(match.group(2)):
                    findings.error(MSG_HTML_IMAGE_ALT_NEEDED.format(path=source_path))
        raw_lines = text.splitlines()
        i = 0
        while i < len(raw_lines):
            line = raw_lines[i]
            if re.match(MERMAID_FENCE_PATTERN, line, re.IGNORECASE):
                end_i = i + 1
                while end_i < len(raw_lines) and not re.match(CODE_FENCE_PATTERN, raw_lines[end_i]):
                    end_i += 1
                surrounding: list[str] = []
                surrounding.extend(raw_lines[max(0, i - 2) : i])
                if end_i < len(raw_lines):
                    surrounding.extend(raw_lines[end_i + 1 : min(len(raw_lines), end_i + 3)])
                surrounding.extend(raw_lines[max(0, i - 2) : min(len(raw_lines), i + 2)])
                context = "\n".join(surrounding).lower()
                if not re.search(VISUAL_DESCRIPTION_PATTERN, context):
                    findings.error(MSG_MERMAID_DESC_NEEDED.format(path=source_path))
                i = end_i + 1
            else:
                i += 1

    def markdownlint_settings(self, repo_root: Path) -> dict[str, Any]:
        config_path = repo_root / MARKDOWNLINT_CONFIG_FILE
        if not config_path.exists():
            return {MARKDOWNLINT_DEFAULT_KEY: True}
        try:
            return json.loads(config_path.read_text(encoding="utf-8"))
        except (OSError, json.JSONDecodeError):
            return {MARKDOWNLINT_DEFAULT_KEY: True}

    def markdown_rule_enabled(self, config: dict[str, Any], rule: str) -> bool:
        value = config.get(rule, config.get(MARKDOWNLINT_DEFAULT_KEY, True))
        return value is not False

    def check_trailing_spaces(self, source_path: str, lines: list[str], findings: Findings) -> None:
        for number, line in enumerate(lines, start=1):
            if len(line) - len(line.rstrip(" ")) > MAX_TRAILING_SPACES:
                findings.error(MSG_MD009.format(path=source_path, line=number))

    def check_tabs(self, source_path: str, lines: list[str], findings: Findings) -> None:
        in_fence = False
        for number, line in enumerate(lines, start=1):
            if re.match(CODE_FENCE_PATTERN, line):
                in_fence = not in_fence
            elif not in_fence and "\t" in line:
                findings.error(MSG_MD010.format(path=source_path, line=number))

    def check_duplicate_headings(self, source_path: str, text: str, findings: Findings) -> None:
        counts: defaultdict[tuple[tuple[str, ...], int, str], int] = defaultdict(int)
        parents: dict[int, str] = {}
        for number, line in enumerate(self.strip_code_fences(text), start=1):
            match = HEADING_RE.match(line)
            if not match:
                continue
            level, name = len(match.group(1)), match.group(2).strip().lower()
            parents = {key: value for key, value in parents.items() if key < level}
            key = (tuple(parents[item] for item in sorted(parents)), level, name)
            counts[key] += 1
            if counts[key] > 1:
                findings.error(MSG_MD024.format(path=source_path, line=number))
            parents[level] = name

    def check_markdown_style(
        self, repo_root: Path, source_path: str, text: str, findings: Findings
    ) -> None:
        config, lines = self.markdownlint_settings(repo_root), text.splitlines()
        if self.markdown_rule_enabled(config, RULE_MD009):
            self.check_trailing_spaces(source_path, lines, findings)
        if self.markdown_rule_enabled(config, RULE_MD010):
            self.check_tabs(source_path, lines, findings)
        if self.markdown_rule_enabled(config, RULE_MD024):
            self.check_duplicate_headings(source_path, text, findings)


# ---------------------------------------------------------------------------
# Module-level convenience functions
# ---------------------------------------------------------------------------

_DEFAULT_MARKDOWN_VALIDATOR = MarkdownValidator()


def heading_anchors(text: str) -> set[str]:
    return _DEFAULT_MARKDOWN_VALIDATOR.heading_anchors(text)


def strip_code_fences(text: str) -> list[str]:
    return _DEFAULT_MARKDOWN_VALIDATOR.strip_code_fences(text)


def resolve_local_link(
    repo_root: Path, source_path: str, raw_target: str
) -> tuple[Path | None, str | None]:
    return _DEFAULT_MARKDOWN_VALIDATOR.resolve_local_link(repo_root, source_path, raw_target)


def check_links(repo_root: Path, source_path: str, text: str, findings: Findings) -> None:
    _DEFAULT_MARKDOWN_VALIDATOR.check_links(repo_root, source_path, text, findings)


def nontrivial_visual_text(value: str) -> bool:
    return _DEFAULT_MARKDOWN_VALIDATOR.nontrivial_visual_text(value)


def check_visual_descriptions(source_path: str, text: str, findings: Findings) -> None:
    _DEFAULT_MARKDOWN_VALIDATOR.check_visual_descriptions(source_path, text, findings)


def markdownlint_settings(repo_root: Path) -> dict[str, Any]:
    return _DEFAULT_MARKDOWN_VALIDATOR.markdownlint_settings(repo_root)


def markdown_rule_enabled(config: dict[str, Any], rule: str) -> bool:
    return _DEFAULT_MARKDOWN_VALIDATOR.markdown_rule_enabled(config, rule)


def check_markdown_style(
    repo_root: Path, source_path: str, text: str, findings: Findings
) -> None:
    _DEFAULT_MARKDOWN_VALIDATOR.check_markdown_style(repo_root, source_path, text, findings)
