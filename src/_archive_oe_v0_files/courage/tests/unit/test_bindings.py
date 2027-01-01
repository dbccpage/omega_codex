"""Unit tests for anomalon_kernel.courage.bridges.bindings."""

from __future__ import annotations

from pathlib import Path

import pytest

from anomalon_kernel.courage.bridges.bindings import (
    _ScanResultHolder,
    _get_import_layer,
    _get_layer,
    _scan_file,
    _scan_legacy,
    publish_event,
    scan,
    scan_legacy,
)


# ---------------------------------------------------------------------------
# _get_layer
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_get_layer_domain():
    """File path containing /domain/ maps to layer 'domain' at level 0."""
    layer, level = _get_layer("/project/src/domain/entities.py")
    assert layer == "domain"
    assert level == 0


@pytest.mark.unit
def test_get_layer_application():
    """File path containing /application/ maps to layer 'application' at level 1."""
    layer, level = _get_layer("/project/src/application/services.py")
    assert layer == "application"
    assert level == 1


@pytest.mark.unit
def test_get_layer_infrastructure():
    """File path containing /infrastructure/ maps to layer 'infrastructure' at level 2."""
    layer, level = _get_layer("/project/src/infrastructure/adapters.py")
    assert layer == "infrastructure"
    assert level == 2


@pytest.mark.unit
def test_get_layer_unknown():
    """File path without any recognised layer returns (None, -1)."""
    layer, level = _get_layer("/project/src/utils/helpers.py")
    assert layer is None
    assert level == -1


# ---------------------------------------------------------------------------
# _get_import_layer
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_get_import_layer_domain():
    """Dotted module name 'domain.entities' resolves to ('domain', 0)."""
    layer, level = _get_import_layer("domain.entities")
    assert layer == "domain"
    assert level == 0


@pytest.mark.unit
def test_get_import_layer_unknown():
    """Module name with no recognised layer part returns (None, -1)."""
    layer, level = _get_import_layer("numpy")
    assert layer is None
    assert level == -1


# ---------------------------------------------------------------------------
# _scan_file
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_scan_file_syntax_error(tmp_path: Path):
    """A file with invalid Python syntax produces a violation whose rule_id
    contains '000' (the Omega-000 syntax-error rule)."""
    bad_file = tmp_path / "broken.py"
    bad_file.write_text("def broken(\n", encoding="utf-8")

    violations = _scan_file(bad_file)

    assert len(violations) >= 1
    rule_ids = [v["rule_id"] for v in violations]
    assert any("000" in rid for rid in rule_ids), (
        f"Expected a rule_id containing '000', got {rule_ids}"
    )
    # The violation should be classified as ERROR severity
    assert violations[0]["severity"] == "ERROR"


@pytest.mark.unit
def test_scan_file_clean(tmp_path: Path):
    """A file with valid Python and no violations (when Rust scanner is
    unavailable) returns an empty violation list."""
    clean_file = tmp_path / "clean.py"
    clean_file.write_text("x = 1\n", encoding="utf-8")

    violations = _scan_file(clean_file)

    # Without the Rust extension, a trivially clean file produces no violations
    assert violations == []


# ---------------------------------------------------------------------------
# _scan_legacy
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_scan_legacy_file(tmp_path: Path):
    """Scanning a single valid .py file yields a ScanResult with verdict
    'Diamond' and files_scanned == 1."""
    py_file = tmp_path / "valid.py"
    py_file.write_text("y = 2\n", encoding="utf-8")

    result = _scan_legacy(str(py_file))

    assert result["verdict"] == "Diamond"
    assert result["files_scanned"] == 1
    assert result["violations"] == []


@pytest.mark.unit
def test_scan_legacy_directory(tmp_path: Path):
    """Scanning a directory with .py files yields files_scanned > 0."""
    (tmp_path / "a.py").write_text("a = 1\n", encoding="utf-8")
    (tmp_path / "b.py").write_text("b = 2\n", encoding="utf-8")

    result = _scan_legacy(str(tmp_path))

    assert result["files_scanned"] > 0
    assert result["verdict"] == "Diamond"


@pytest.mark.unit
def test_scan_legacy_nonexistent(tmp_path: Path):
    """Scanning a path that does not exist returns Diamond with 0 files."""
    nonexistent = tmp_path / "does_not_exist.py"

    result = _scan_legacy(str(nonexistent))

    assert result["verdict"] == "Diamond"
    assert result["files_scanned"] == 0


# ---------------------------------------------------------------------------
# _ScanResultHolder
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_scan_result_holder_defaults():
    """Constructing _ScanResultHolder with just a verdict gives empty
    containers for violations, by_rule, by_severity, by_file and
    files_scanned == 0."""
    holder = _ScanResultHolder("Diamond")

    assert holder.verdict == "Diamond"
    assert holder.violations == []
    assert holder.by_rule == {}
    assert holder.by_severity == {}
    assert holder.by_file == {}
    assert holder.files_scanned == 0


# ---------------------------------------------------------------------------
# scan (adapter entry)
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_scan_adapter_emits_logs(tmp_path: Path):
    """scan() must not crash and must return a _ScanResultHolder."""
    py_file = tmp_path / "sample.py"
    py_file.write_text("z = 3\n", encoding="utf-8")

    result = scan(str(py_file), trace_id="test-trace-001", step=1)

    assert isinstance(result, _ScanResultHolder)
    assert result.verdict in ("Diamond", "Goo", "Coal")


# ---------------------------------------------------------------------------
# publish_event
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_publish_event_empty():
    """Passing an empty dict to publish_event is a no-op (must not crash)."""
    # Should return None silently
    result = publish_event({})
    assert result is None


# ---------------------------------------------------------------------------
# Verdict integration: Coal vs Diamond
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_verdict_coal(tmp_path: Path):
    """A file with a syntax error (ERROR severity) must produce verdict 'Coal'."""
    bad_file = tmp_path / "syntax_err.py"
    bad_file.write_text("def broken(\n", encoding="utf-8")

    result = _scan_legacy(str(bad_file))

    assert result["verdict"] == "Coal"


@pytest.mark.unit
def test_verdict_diamond(tmp_path: Path):
    """A clean file with no violations must produce verdict 'Diamond'."""
    good_file = tmp_path / "perfect.py"
    good_file.write_text("x = 1\n", encoding="utf-8")

    result = _scan_legacy(str(good_file))

    assert result["verdict"] == "Diamond"
