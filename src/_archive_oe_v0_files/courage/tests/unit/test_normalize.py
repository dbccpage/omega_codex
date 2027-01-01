"""Comprehensive unit tests for anomalon_kernel.courage.application.normalize."""
from __future__ import annotations

import json
from pathlib import Path

import pytest

from anomalon_kernel.courage.application.normalize import (
    _FileFormat,
    _detect_format,
    _looks_like_json,
    _repair_json,
    _nice_key,
    _derive_title,
    _render_dict,
    _render_list,
    _json_to_markdown,
    _normalize_markdown,
    _normalize_file,
)


# ── _detect_format ───────────────────────────────────────────────


@pytest.mark.unit
def test_detect_format_valid_json():
    """Valid JSON string with .json extension is detected as VALID_JSON."""
    result = _detect_format('{"key": "val"}', ".json")
    assert result == _FileFormat.VALID_JSON


@pytest.mark.unit
def test_detect_format_broken_json():
    """Malformed JSON-like text starting with { is detected as BROKEN_JSON."""
    result = _detect_format("{key: val}", ".json")
    assert result == _FileFormat.BROKEN_JSON


@pytest.mark.unit
def test_detect_format_clean_markdown():
    """Markdown text with a heading and .md extension is CLEAN_MARKDOWN."""
    result = _detect_format("# Title\ntext", ".md")
    assert result == _FileFormat.CLEAN_MARKDOWN


@pytest.mark.unit
def test_detect_format_headless_markdown():
    """Plain text with .md extension but no heading is HEADLESS_MARKDOWN."""
    result = _detect_format("some text", ".md")
    assert result == _FileFormat.HEADLESS_MARKDOWN


@pytest.mark.unit
def test_detect_format_unknown():
    """A .py extension with non-JSON content returns UNKNOWN."""
    result = _detect_format("print('hello')", ".py")
    assert result == _FileFormat.UNKNOWN


@pytest.mark.unit
def test_detect_format_valid_json_ignores_extension():
    """Valid JSON is recognized regardless of extension."""
    result = _detect_format('[1, 2, 3]', ".txt")
    assert result == _FileFormat.VALID_JSON


@pytest.mark.unit
def test_detect_format_txt_extension_headless():
    """.txt extension with plain text is treated like markdown (headless)."""
    result = _detect_format("no heading here", ".txt")
    assert result == _FileFormat.HEADLESS_MARKDOWN


@pytest.mark.unit
def test_detect_format_markdown_extension():
    """.markdown extension with heading is CLEAN_MARKDOWN."""
    result = _detect_format("## Section\ncontent", ".markdown")
    assert result == _FileFormat.CLEAN_MARKDOWN


# ── _looks_like_json ─────────────────────────────────────────────


@pytest.mark.unit
def test_looks_like_json_true_brace():
    """Text starting with '{' is recognized as JSON-like."""
    assert _looks_like_json('{"key": "value"}') is True


@pytest.mark.unit
def test_looks_like_json_true_bracket():
    """Text starting with '[' is recognized as JSON-like."""
    assert _looks_like_json("[1, 2, 3]") is True


@pytest.mark.unit
def test_looks_like_json_false():
    """Plain text without JSON markers returns False."""
    assert _looks_like_json("Hello world") is False


@pytest.mark.unit
def test_looks_like_json_empty():
    """Empty string returns False."""
    assert _looks_like_json("") is False


@pytest.mark.unit
def test_looks_like_json_whitespace_only():
    """Whitespace-only string returns False."""
    assert _looks_like_json("   \n  \t  ") is False


@pytest.mark.unit
def test_looks_like_json_leading_whitespace():
    """JSON with leading whitespace is still recognized."""
    assert _looks_like_json("  \n  {\"a\": 1}") is True


@pytest.mark.unit
def test_looks_like_json_json_on_later_line():
    """JSON appearing on a later line (within first 3) is detected."""
    text = "some header\n{\"key\": \"val\"}\nmore text"
    assert _looks_like_json(text) is True


# ── _repair_json ─────────────────────────────────────────────────


@pytest.mark.unit
def test_repair_json_valid():
    """Already-valid JSON passes through unchanged."""
    data = {"a": 1, "b": [2, 3]}
    result = _repair_json(json.dumps(data))
    assert result == data


@pytest.mark.unit
def test_repair_json_trailing_commas():
    """Trailing commas in objects and arrays are repaired."""
    text = '{"a": 1, "b": [2, 3,],}'
    result = _repair_json(text)
    assert result == {"a": 1, "b": [2, 3]}


@pytest.mark.unit
def test_repair_json_jsonl():
    """Multiple JSON objects on separate lines (JSONL) are collected into a list."""
    text = '{"a": 1}\n{"b": 2}\n{"c": 3}'
    result = _repair_json(text)
    assert result == [{"a": 1}, {"b": 2}, {"c": 3}]


@pytest.mark.unit
def test_repair_json_jsonl_with_trailing_commas():
    """JSONL lines with trailing commas are handled."""
    text = '{"a": 1},\n{"b": 2},'
    result = _repair_json(text)
    assert result == [{"a": 1}, {"b": 2}]


@pytest.mark.unit
def test_repair_json_code_fence():
    """JSON wrapped in a code fence is extracted."""
    text = "Here is data:\n```json\n{\"key\": \"value\"}\n```\nEnd."
    result = _repair_json(text)
    assert result == [{"key": "value"}]


@pytest.mark.unit
def test_repair_json_code_fence_no_lang():
    """JSON in a code fence without language tag is extracted."""
    text = "```\n{\"x\": 42}\n```"
    result = _repair_json(text)
    assert result == [{"x": 42}]


@pytest.mark.unit
def test_repair_json_extract_braces():
    """JSON embedded in surrounding text is extracted via brace matching."""
    text = 'prefix text {"name": "test", "val": 99} suffix text'
    result = _repair_json(text)
    assert result == {"name": "test", "val": 99}


@pytest.mark.unit
def test_repair_json_unfixable():
    """Truly broken content that no strategy can fix returns None."""
    result = _repair_json("this is just plain text with no json at all")
    assert result is None


@pytest.mark.unit
def test_repair_json_empty_lines_skipped():
    """Empty lines and bare brackets in JSONL are skipped."""
    text = "[\n{\"a\": 1}\n{\"b\": 2}\n]"
    result = _repair_json(text)
    assert isinstance(result, list)
    assert {"a": 1} in result
    assert {"b": 2} in result


# ── _nice_key ────────────────────────────────────────────────────


@pytest.mark.unit
def test_nice_key():
    """Underscores are replaced by spaces and result is title-cased."""
    assert _nice_key("my_key") == "My Key"


@pytest.mark.unit
def test_nice_key_hyphens():
    """Hyphens are also replaced by spaces and result is title-cased."""
    assert _nice_key("some-other-key") == "Some Other Key"


@pytest.mark.unit
def test_nice_key_mixed():
    """Mixed underscores and hyphens are both converted."""
    assert _nice_key("first_part-second") == "First Part Second"


@pytest.mark.unit
def test_nice_key_single_word():
    """A single word is title-cased."""
    assert _nice_key("status") == "Status"


# ── _derive_title ────────────────────────────────────────────────


@pytest.mark.unit
def test_derive_title_from_dict_title():
    """Extracts 'title' field from dict when present."""
    data = {"title": "My Document", "other": "stuff"}
    assert _derive_title(data, "fallback.json") == "My Document"


@pytest.mark.unit
def test_derive_title_from_dict_name():
    """Extracts 'name' field when 'title' is absent."""
    data = {"name": "The Name", "value": 42}
    assert _derive_title(data, "fallback.json") == "The Name"


@pytest.mark.unit
def test_derive_title_from_dict_subject():
    """Extracts 'subject' field."""
    data = {"subject": "Physics 101", "content": "..."}
    assert _derive_title(data, "fallback.json") == "Physics 101"


@pytest.mark.unit
def test_derive_title_from_dict_priority_order():
    """'title' takes precedence over 'name' and 'subject'."""
    data = {"title": "Winner", "name": "Loser", "subject": "Also Loser"}
    assert _derive_title(data, "fallback.json") == "Winner"


@pytest.mark.unit
def test_derive_title_fallback():
    """When no title field exists, derives from filename."""
    data = {"unrelated": "content"}
    result = _derive_title(data, "my_cool_document.json")
    assert result == "My Cool Document"


@pytest.mark.unit
def test_derive_title_fallback_from_list():
    """List input always falls back to filename-derived title."""
    data = [1, 2, 3]
    result = _derive_title(data, "data_items.json")
    assert result == "Data Items"


@pytest.mark.unit
def test_derive_title_non_string_field_skipped():
    """Non-string title field is skipped, falls back to filename."""
    data = {"title": 42, "name": ["not", "a", "string"]}
    result = _derive_title(data, "backup_name.json")
    assert result == "Backup Name"


# ── _render_dict ─────────────────────────────────────────────────


@pytest.mark.unit
def test_render_dict_strings():
    """String values are rendered as bold-key bullet points."""
    lines: list[str] = []
    _render_dict({"greeting": "hello", "farewell": "goodbye"}, lines, depth=0)
    output = "\n".join(lines)
    assert "- **Greeting:** hello" in output
    assert "- **Farewell:** goodbye" in output


@pytest.mark.unit
def test_render_dict_numbers_and_bools():
    """Numeric and boolean values are rendered as bullets."""
    lines: list[str] = []
    _render_dict({"count": 7, "ratio": 3.14, "active": True}, lines, depth=0)
    output = "\n".join(lines)
    assert "- **Count:** 7" in output
    assert "- **Ratio:** 3.14" in output
    assert "- **Active:** True" in output


@pytest.mark.unit
def test_render_dict_none_value():
    """None values are rendered with '*(not specified)*'."""
    lines: list[str] = []
    _render_dict({"missing": None}, lines, depth=0)
    output = "\n".join(lines)
    assert "- **Missing:** *(not specified)*" in output


@pytest.mark.unit
def test_render_dict_long_string():
    """Strings over 120 chars are rendered as block content, not inline bullet."""
    lines: list[str] = []
    long_value = "x" * 150
    _render_dict({"essay": long_value}, lines, depth=0)
    output = "\n".join(lines)
    assert "**Essay:**" in output
    assert long_value in output
    # Should NOT be a bullet-point line
    assert "- **Essay:**" not in output


@pytest.mark.unit
def test_render_dict_multiline_string():
    """Multi-line strings are rendered as block content."""
    lines: list[str] = []
    _render_dict({"body": "line one\nline two"}, lines, depth=0)
    output = "\n".join(lines)
    assert "**Body:**" in output
    assert "line one\nline two" in output


@pytest.mark.unit
def test_render_dict_nested():
    """Nested dicts produce sub-headings at the correct depth."""
    lines: list[str] = []
    _render_dict({"metadata": {"author": "Alice", "year": 2025}}, lines, depth=0)
    output = "\n".join(lines)
    assert "## Metadata" in output
    assert "- **Author:** Alice" in output
    assert "- **Year:** 2025" in output


@pytest.mark.unit
def test_render_dict_with_list():
    """List values produce sub-headings and delegate to _render_list."""
    lines: list[str] = []
    _render_dict({"tags": ["alpha", "beta"]}, lines, depth=0)
    output = "\n".join(lines)
    assert "## Tags" in output
    assert "- alpha" in output
    assert "- beta" in output


@pytest.mark.unit
def test_render_dict_heading_depth_capped_at_6():
    """Heading depth is capped at h6 even for deeply nested structures."""
    lines: list[str] = []
    _render_dict({"inner": {"key": "val"}}, lines, depth=5)
    output = "\n".join(lines)
    # depth=5, so heading is min(5+2, 6) = 6
    assert "######" in output
    # Should NOT have 7 or more hashes
    assert "#######" not in output


# ── _render_list ─────────────────────────────────────────────────


@pytest.mark.unit
def test_render_list_dicts():
    """List of dicts produces headings derived from item fields."""
    lines: list[str] = []
    items = [
        {"name": "Alpha", "value": 1},
        {"name": "Beta", "value": 2},
    ]
    _render_list(items, lines, depth=0, parent_key="entries")
    output = "\n".join(lines)
    assert "Alpha" in output
    assert "Beta" in output
    assert "- **Value:** 1" in output
    assert "- **Value:** 2" in output


@pytest.mark.unit
def test_render_list_strings():
    """List of strings produces simple bullet points."""
    lines: list[str] = []
    _render_list(["one", "two", "three"], lines, depth=0, parent_key="items")
    output = "\n".join(lines)
    assert "- one" in output
    assert "- two" in output
    assert "- three" in output


@pytest.mark.unit
def test_render_list_dicts_fallback_heading():
    """Dicts without name/title fields get headings from parent_key."""
    lines: list[str] = []
    items = [{"value": 1}, {"value": 2}]
    _render_list(items, lines, depth=0, parent_key="entries")
    output = "\n".join(lines)
    # parent_key "entries" -> singular "entrie" -> "Entrie 1"
    assert "Entrie 1" in output or "Entry 1" in output or "Item 1" in output


@pytest.mark.unit
def test_render_list_mixed_types():
    """Non-string, non-dict items are rendered as bullets with str()."""
    lines: list[str] = []
    _render_list([42, 3.14, True], lines, depth=0)
    output = "\n".join(lines)
    assert "- 42" in output
    assert "- 3.14" in output
    assert "- True" in output


# ── _json_to_markdown ────────────────────────────────────────────


@pytest.mark.unit
def test_json_to_markdown_dict():
    """Full conversion of a dict produces YAML header and markdown body."""
    data = {"title": "Test Doc", "author": "Bob", "score": 95}
    result = _json_to_markdown(data, "test_doc.json")
    assert result.startswith("---\n")
    assert "title: Test Doc" in result
    assert "source: test_doc.json" in result
    assert "format: json_to_markdown" in result
    assert "# Test Doc" in result
    assert "- **Author:** Bob" in result
    assert "- **Score:** 95" in result
    assert result.endswith("\n")


@pytest.mark.unit
def test_json_to_markdown_list():
    """List input is rendered with parent_key derived from source_name."""
    data = [{"name": "Item A"}, {"name": "Item B"}]
    result = _json_to_markdown(data, "my_items.json")
    assert "---\n" in result
    assert "title: My Items" in result
    assert "# My Items" in result
    assert "Item A" in result
    assert "Item B" in result


@pytest.mark.unit
def test_json_to_markdown_dict_without_title_field():
    """Dict without a title field derives title from source_name."""
    data = {"key": "value"}
    result = _json_to_markdown(data, "some_data.json")
    assert "title: Some Data" in result
    assert "# Some Data" in result


# ── _normalize_markdown ──────────────────────────────────────────


@pytest.mark.unit
def test_normalize_markdown_with_header():
    """Markdown already starting with '---' YAML header passes through."""
    text = "---\ntitle: Existing\n---\n\n# Content\n\nBody text."
    result = _normalize_markdown(text, "source.md")
    assert result.startswith("---\n")
    assert "title: Existing" in result
    assert "# Content" in result
    assert result.endswith("\n")


@pytest.mark.unit
def test_normalize_markdown_with_heading():
    """Markdown with '#' heading but no YAML header gets a header prepended."""
    text = "# My Title\n\nSome content here."
    result = _normalize_markdown(text, "source.md")
    assert result.startswith("---\n")
    assert "title: My Title" in result
    assert "source: source.md" in result
    assert "# My Title" in result
    assert "Some content here." in result


@pytest.mark.unit
def test_normalize_markdown_headless():
    """Text without heading or YAML header gets both added."""
    text = "Just some plain text without any headings."
    result = _normalize_markdown(text, "plain_notes.md")
    assert result.startswith("---\n")
    assert "title: Plain Notes" in result
    assert "source: plain_notes.md" in result
    assert "# Plain Notes" in result


@pytest.mark.unit
def test_normalize_markdown_with_heading_preserves_body():
    """The original body text is preserved when adding a YAML header."""
    text = "## Section One\n\nParagraph content."
    result = _normalize_markdown(text, "doc.md")
    assert "## Section One" in result
    assert "Paragraph content." in result


# ── _normalize_file ──────────────────────────────────────────────


@pytest.mark.unit
def test_normalize_file_valid_json(tmp_path: Path):
    """A valid JSON file is converted to markdown."""
    p = tmp_path / "data.json"
    p.write_text('{"title": "Hello", "count": 5}', encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert fmt == _FileFormat.VALID_JSON
    assert content is not None
    assert "---" in content
    assert "title: Hello" in content
    assert "# Hello" in content
    assert "- **Count:** 5" in content


@pytest.mark.unit
def test_normalize_file_broken_json_repairable(tmp_path: Path):
    """Broken but repairable JSON is repaired and converted to markdown."""
    p = tmp_path / "broken.json"
    p.write_text('{"name": "Fixed",}', encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert fmt == _FileFormat.BROKEN_JSON
    assert content is not None
    assert "title: Fixed" in content


@pytest.mark.unit
def test_normalize_file_broken_json_unfixable(tmp_path: Path):
    """Unrepairable broken JSON returns None."""
    p = tmp_path / "hopeless.json"
    # Starts with { so detected as broken JSON, but no strategy can fix it
    p.write_text("{totally not json at all and cannot be repaired!!", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert fmt == _FileFormat.BROKEN_JSON
    assert content is None


@pytest.mark.unit
def test_normalize_file_markdown(tmp_path: Path):
    """A markdown file is normalized (YAML header added if missing)."""
    p = tmp_path / "notes.md"
    p.write_text("# My Notes\n\nContent here.", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert fmt == _FileFormat.CLEAN_MARKDOWN
    assert content is not None
    assert content.startswith("---\n")
    assert "title: My Notes" in content


@pytest.mark.unit
def test_normalize_file_headless_markdown(tmp_path: Path):
    """Headless markdown gets full header treatment."""
    p = tmp_path / "raw.md"
    p.write_text("Just text without heading.", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert fmt == _FileFormat.HEADLESS_MARKDOWN
    assert content is not None
    assert "title: Raw" in content
    assert "# Raw" in content


@pytest.mark.unit
def test_normalize_file_unreadable(tmp_path: Path):
    """A binary file that fails both UTF-8 and Latin-1 decoding returns unreadable."""
    p = tmp_path / "garbage.bin"
    # Write raw bytes that will fail latin-1 read when the file is made
    # unreadable by the OS. Instead, we make the path unreadable.
    p.write_bytes(b"some content")
    # Overwrite with a path that does not exist to trigger OSError
    fake_path = tmp_path / "nonexistent_subdir" / "file.txt"
    content, fmt = _normalize_file(fake_path, verbose=False)
    assert content is None
    assert fmt == "unreadable"


@pytest.mark.unit
def test_normalize_file_empty(tmp_path: Path):
    """An empty file returns (None, 'empty')."""
    p = tmp_path / "empty.txt"
    p.write_text("", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert content is None
    assert fmt == "empty"


@pytest.mark.unit
def test_normalize_file_whitespace_only(tmp_path: Path):
    """A file with only whitespace is treated as empty."""
    p = tmp_path / "spaces.txt"
    p.write_text("   \n  \n  ", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert content is None
    assert fmt == "empty"


@pytest.mark.unit
def test_normalize_file_unknown_extension_with_json(tmp_path: Path):
    """A .py file containing JSON-like content is recovered via fallback."""
    p = tmp_path / "data.py"
    p.write_text('{"recovered": true}', encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    # The extension is .py so _detect_format returns VALID_JSON (since it
    # starts with { and parses), which triggers the VALID_JSON branch.
    assert content is not None
    assert "---" in content


@pytest.mark.unit
def test_normalize_file_unknown_ext_plain_text(tmp_path: Path):
    """A .py file with plain text falls back to markdown normalization."""
    p = tmp_path / "script.py"
    p.write_text("def main(): pass", encoding="utf-8")
    content, fmt = _normalize_file(p, verbose=False)
    assert content is not None
    assert fmt == "fallback_markdown"
    assert "---" in content


@pytest.mark.unit
def test_normalize_file_latin1_fallback(tmp_path: Path):
    """A file with Latin-1 encoding is read via fallback codec."""
    p = tmp_path / "latin.md"
    # Write bytes that are valid Latin-1 but not valid UTF-8
    p.write_bytes(b"# Title\n\nCaf\xe9 content with accents.\n")
    content, fmt = _normalize_file(p, verbose=False)
    assert content is not None
    assert "Title" in content


# ── _FileFormat constants ────────────────────────────────────────


@pytest.mark.unit
def test_file_format_constants_are_strings():
    """All _FileFormat constants are distinct non-empty strings."""
    values = [
        _FileFormat.VALID_JSON,
        _FileFormat.BROKEN_JSON,
        _FileFormat.CLEAN_MARKDOWN,
        _FileFormat.HEADLESS_MARKDOWN,
        _FileFormat.UNKNOWN,
    ]
    assert all(isinstance(v, str) for v in values)
    assert all(len(v) > 0 for v in values)
    assert len(set(values)) == len(values), "Format constants must be unique"
