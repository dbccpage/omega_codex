"""Unit tests for anomalon_kernel.courage.application.ingest.

Covers: _HTMLTextExtractor, _strip_html, _read_text_file,
        _chunk_content, _classify_domain, _parse_raw_file.
"""
from __future__ import annotations

from pathlib import Path

import pytest

from anomalon_kernel.courage.application.ingest import (
    _HTMLTextExtractor,
    _chunk_content,
    _classify_domain,
    _parse_raw_file,
    _read_text_file,
    _strip_html,
)


# ── _HTMLTextExtractor ───────────────────────────────────────────


@pytest.mark.unit
def test_html_text_extractor_basic():
    """Strips tags and keeps text content."""
    extractor = _HTMLTextExtractor()
    extractor.feed("<p>Hello</p> <b>world</b>")
    result = extractor.get_text()
    assert "Hello" in result
    assert "world" in result
    # No HTML tags should remain.
    assert "<p>" not in result
    assert "<b>" not in result


@pytest.mark.unit
def test_html_text_extractor_skip_script():
    """Content inside <script> tags is excluded."""
    extractor = _HTMLTextExtractor()
    extractor.feed(
        "<p>Visible</p><script>var x = 1;</script><p>Also visible</p>"
    )
    result = extractor.get_text()
    assert "Visible" in result
    assert "Also visible" in result
    assert "var x" not in result


@pytest.mark.unit
def test_html_text_extractor_skip_style():
    """Content inside <style> tags is excluded."""
    extractor = _HTMLTextExtractor()
    extractor.feed(
        "<div>Keep me</div><style>body { color: red; }</style><span>And me</span>"
    )
    result = extractor.get_text()
    assert "Keep me" in result
    assert "And me" in result
    assert "color: red" not in result
    assert "body" not in result


# ── _strip_html ──────────────────────────────────────────────────


@pytest.mark.unit
def test_strip_html_clean():
    """End-to-end stripping of well-formed HTML."""
    html = "<html><body><h1>Title</h1><p>Paragraph text.</p></body></html>"
    result = _strip_html(html)
    assert "Title" in result
    assert "Paragraph text." in result
    assert "<h1>" not in result
    assert "<p>" not in result


@pytest.mark.unit
def test_strip_html_malformed():
    """Extracts text from malformed HTML via regex fallback or tolerant parser."""
    malformed = "<p>Some text<br>more text<div>nested"
    result = _strip_html(malformed)
    # Regardless of whether the parser or regex path is taken, text should survive.
    assert "Some text" in result
    assert "more text" in result
    assert "nested" in result


# ── _read_text_file ──────────────────────────────────────────────


@pytest.mark.unit
def test_read_text_file_utf8(tmp_path: Path):
    """Reads a standard UTF-8 file correctly."""
    p = tmp_path / "hello.txt"
    p.write_text("Hello, world!", encoding="utf-8")
    result = _read_text_file(p)
    assert result == "Hello, world!"


@pytest.mark.unit
def test_read_text_file_latin1(tmp_path: Path):
    """Falls back to latin-1 for bytes that are not valid UTF-8."""
    p = tmp_path / "latin.txt"
    # Write raw latin-1 bytes that are invalid in UTF-8.
    # \xe9 is 'e-acute' in latin-1, and is an invalid continuation byte in utf-8.
    p.write_bytes(b"caf\xe9 au lait")
    result = _read_text_file(p)
    assert result is not None
    assert "caf" in result
    assert "lait" in result


@pytest.mark.unit
def test_read_text_file_empty(tmp_path: Path):
    """Returns None for an empty file."""
    p = tmp_path / "empty.txt"
    p.write_text("", encoding="utf-8")
    result = _read_text_file(p)
    assert result is None


@pytest.mark.unit
def test_read_text_file_missing(tmp_path: Path):
    """Returns None for a nonexistent file."""
    p = tmp_path / "does_not_exist.txt"
    result = _read_text_file(p)
    assert result is None


# ── _chunk_content ───────────────────────────────────────────────


@pytest.mark.unit
def test_chunk_content_short():
    """Short text that fits in a single chunk is returned as-is."""
    text = "Short paragraph."
    chunks = _chunk_content(text, max_chars=4000)
    assert chunks == [text]


@pytest.mark.unit
def test_chunk_content_long():
    """Long text with multiple paragraphs splits at paragraph boundaries."""
    paragraphs = [f"Paragraph {i}. " * 20 for i in range(10)]
    text = "\n\n".join(paragraphs)
    chunks = _chunk_content(text, max_chars=500)
    assert len(chunks) > 1
    # Every original paragraph should appear in some chunk.
    joined = " ".join(chunks)
    for i in range(10):
        assert f"Paragraph {i}." in joined


@pytest.mark.unit
def test_chunk_content_single_paragraph():
    """A single long paragraph splits at sentence boundaries."""
    sentences = [f"Sentence number {i}." for i in range(100)]
    text = " ".join(sentences)  # One paragraph, no double newlines.
    chunks = _chunk_content(text, max_chars=200)
    assert len(chunks) > 1
    # All sentence content should be preserved across chunks.
    joined = " ".join(chunks)
    for i in range(100):
        assert f"Sentence number {i}." in joined


@pytest.mark.unit
def test_chunk_content_max_chars():
    """Each chunk respects the max_chars limit."""
    paragraphs = [f"Para {i}. " * 30 for i in range(20)]
    text = "\n\n".join(paragraphs)
    max_chars = 300
    chunks = _chunk_content(text, max_chars=max_chars)
    for chunk in chunks:
        assert len(chunk) <= max_chars


# ── _classify_domain ─────────────────────────────────────────────


@pytest.mark.unit
def test_classify_domain_quantum(tmp_path: Path):
    """'qm' in path triggers physics.quantum_mechanics."""
    raw_dir = tmp_path / "raw"
    raw_dir.mkdir()
    p = raw_dir / "qm_basics.md"
    p.write_text("quantum content")
    result = _classify_domain(p, raw_dir, "quantum content")
    assert result == "physics.quantum_mechanics"


@pytest.mark.unit
def test_classify_domain_russian(tmp_path: Path):
    """'russian' in path triggers language.russian."""
    raw_dir = tmp_path / "raw"
    raw_dir.mkdir()
    p = raw_dir / "russian_vocab.txt"
    p.write_text("words")
    result = _classify_domain(p, raw_dir, "words")
    assert result == "language.russian"


@pytest.mark.unit
def test_classify_domain_python(tmp_path: Path):
    """'python' in path triggers programming.python."""
    raw_dir = tmp_path / "raw"
    (raw_dir / "python").mkdir(parents=True)
    p = raw_dir / "python" / "tutorial.md"
    p.write_text("def hello(): pass")
    result = _classify_domain(p, raw_dir, "def hello(): pass")
    assert result == "programming.python"


@pytest.mark.unit
def test_classify_domain_sql(tmp_path: Path):
    """'.sql' extension triggers programming.sql."""
    raw_dir = tmp_path / "raw"
    raw_dir.mkdir()
    p = raw_dir / "schema.sql"
    p.write_text("CREATE TABLE t (id INT);")
    result = _classify_domain(p, raw_dir, "CREATE TABLE t (id INT);")
    assert result == "programming.sql"


@pytest.mark.unit
def test_classify_domain_math(tmp_path: Path):
    """'algebra' in filename triggers mathematics."""
    raw_dir = tmp_path / "raw"
    raw_dir.mkdir()
    p = raw_dir / "linear_algebra.md"
    p.write_text("vectors and matrices")
    result = _classify_domain(p, raw_dir, "vectors and matrices")
    assert result == "mathematics"


@pytest.mark.unit
def test_classify_domain_general(tmp_path: Path):
    """Unknown content defaults to 'general'."""
    raw_dir = tmp_path / "raw"
    raw_dir.mkdir()
    p = raw_dir / "random_notes.txt"
    p.write_text("assorted stuff")
    result = _classify_domain(p, raw_dir, "assorted stuff")
    assert result == "general"


# ── _parse_raw_file ──────────────────────────────────────────────


@pytest.mark.unit
def test_parse_raw_file_text(tmp_path: Path):
    """Reads plain text files (.py, .md, .txt) and returns content + format."""
    for ext, expected_fmt in [(".py", "py"), (".md", "md"), (".txt", "txt")]:
        p = tmp_path / f"sample{ext}"
        p.write_text("file content here", encoding="utf-8")
        content, fmt = _parse_raw_file(p)
        assert content == "file content here", f"Failed for {ext}"
        assert fmt == expected_fmt, f"Expected format '{expected_fmt}' for {ext}, got '{fmt}'"


@pytest.mark.unit
def test_parse_raw_file_html(tmp_path: Path):
    """HTML files are stripped of tags and returned with format 'html'."""
    p = tmp_path / "page.html"
    p.write_text(
        "<html><body><p>Extracted text.</p></body></html>",
        encoding="utf-8",
    )
    content, fmt = _parse_raw_file(p)
    assert content is not None
    assert "Extracted text." in content
    assert "<p>" not in content
    assert fmt == "html"


@pytest.mark.unit
def test_parse_raw_file_unsupported(tmp_path: Path):
    """Unsupported extensions return (None, 'unsupported_extension:...')."""
    p = tmp_path / "archive.zip"
    p.write_bytes(b"PK\x03\x04fake")
    content, reason = _parse_raw_file(p)
    assert content is None
    assert reason.startswith("unsupported_extension:")
    assert ".zip" in reason
