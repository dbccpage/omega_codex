"""Integration tests for anomalon_kernel.courage.application.govern.

Exercises the ``run()`` function end-to-end using the ``tmp_root`` fixture
with real files on disk, capturing stdout via ``capsys``.

Because ``Paths.__init__`` resolves ``_courage`` from ``Path(__file__)``
(the installed package location), we patch the ``Paths`` class inside the
govern module so that ``lambda_registry``, ``hardened_lambdas_dir``, etc.
resolve inside the temporary directory tree.
"""

from __future__ import annotations

import json
from pathlib import Path
from unittest.mock import patch

import pytest

from anomalon_kernel.courage.application.govern import run
from anomalon_kernel.courage.infrastructure.configuration import Paths


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------


def _registry_path(tmp_root: Path) -> Path:
    return (
        tmp_root
        / "anomalon_kernel"
        / "courage"
        / ".intelligence"
        / ".knowledge"
        / ".hardened_lambdas"
        / "lambda_registry.jsonl"
    )


def _hardened_dir(tmp_root: Path) -> Path:
    return (
        tmp_root
        / "anomalon_kernel"
        / "courage"
        / ".intelligence"
        / ".knowledge"
        / ".hardened_lambdas"
    )


def _write_registry(tmp_root: Path, entries: list[dict | str]) -> None:
    """Write entries to the lambda registry JSONL file."""
    rp = _registry_path(tmp_root)
    rp.parent.mkdir(parents=True, exist_ok=True)
    lines = []
    for entry in entries:
        if isinstance(entry, dict):
            lines.append(json.dumps(entry, ensure_ascii=False))
        else:
            lines.append(entry)
    rp.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _make_valid_entry(**overrides) -> dict:
    """Create a valid registry entry with optional overrides."""
    base = {
        "id": "L001",
        "name": "Test Lambda",
        "tier": 0,
        "domain": "physics",
        "status": "Diamond",
        "source_file": "",
        "substrate": "Python",
    }
    base.update(overrides)
    return base


def _make_patched_paths_cls(tmp_root: Path):
    """Return a Paths subclass whose _courage points into tmp_root."""
    courage_dir = tmp_root / "anomalon_kernel" / "courage"

    class _TestPaths(Paths):
        def __init__(self, root=None):
            super().__init__(root)
            self._courage = courage_dir

    return _TestPaths


def _run_json(tmp_root: Path, capsys) -> dict:
    """Run govern with --json and return parsed report dict."""
    patched_cls = _make_patched_paths_cls(tmp_root)
    with patch("anomalon_kernel.courage.application.govern.Paths", patched_cls):
        run(tmp_root, ["--json"])
    captured = capsys.readouterr()
    return json.loads(captured.out)


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


@pytest.mark.integration
class TestGovernIntegration:
    """End-to-end governance audit tests."""

    def test_govern_clean_registry(self, tmp_root: Path, capsys) -> None:
        """A registry with valid entries produces 0 errors and 0 warnings."""
        source = _hardened_dir(tmp_root) / "l001.py"
        source.parent.mkdir(parents=True, exist_ok=True)
        source.write_text("# lambda L001", encoding="utf-8")

        _write_registry(tmp_root, [
            _make_valid_entry(id="L001", source_file="l001.py"),
        ])

        report = _run_json(tmp_root, capsys)

        assert report["errors"] == 0
        assert report["warnings"] == 0
        assert report["total_lambdas"] == 1

    def test_govern_broken_registry(self, tmp_root: Path, capsys) -> None:
        """A registry with an invalid status and non-int tier produces issues."""
        _write_registry(tmp_root, [
            _make_valid_entry(
                id="L001",
                tier="bad",
                status="BadStatus",
            ),
        ])

        report = _run_json(tmp_root, capsys)

        # tier="bad" -> INVALID_TIER (ERROR), status="BadStatus" -> INVALID_STATUS (WARN)
        assert report["errors"] > 0 or report["warnings"] > 0
        rules = {issue["rule"] for issue in report["issues"]}
        assert "INVALID_TIER" in rules or "INVALID_STATUS" in rules

    def test_govern_json_output(self, tmp_root: Path, capsys) -> None:
        """The --json flag produces parseable JSON with expected top-level keys."""
        _write_registry(tmp_root, [
            _make_valid_entry(id="L001"),
        ])

        report = _run_json(tmp_root, capsys)

        assert "total_lambdas" in report
        assert "errors" in report
        assert "warnings" in report
        assert "tier_distribution" in report
        assert "status_distribution" in report
        assert "issues" in report

    def test_govern_missing_registry(self, tmp_root: Path, capsys) -> None:
        """When no registry file exists, an error message is printed."""
        patched_cls = _make_patched_paths_cls(tmp_root)
        with patch("anomalon_kernel.courage.application.govern.Paths", patched_cls):
            run(tmp_root, [])

        captured = capsys.readouterr()
        assert "ERROR" in captured.out or "not found" in captured.out.lower()

    def test_govern_duplicate_id_detection(self, tmp_root: Path, capsys) -> None:
        """Two entries sharing the same ID trigger a DUPLICATE_ID error."""
        _write_registry(tmp_root, [
            _make_valid_entry(id="L042", name="First"),
            _make_valid_entry(id="L042", name="Second"),
        ])

        report = _run_json(tmp_root, capsys)

        assert report["duplicate_ids"] >= 1
        dup_issues = [i for i in report["issues"] if i["rule"] == "DUPLICATE_ID"]
        assert len(dup_issues) >= 1

    def test_govern_multi_entry_distributions(self, tmp_root: Path, capsys) -> None:
        """Tier and status distributions are computed correctly across entries."""
        hdir = _hardened_dir(tmp_root)
        hdir.mkdir(parents=True, exist_ok=True)
        for name in ("l001.py", "l002.py", "l003.py"):
            (hdir / name).write_text("# stub", encoding="utf-8")

        _write_registry(tmp_root, [
            _make_valid_entry(id="L001", tier=0, status="Diamond", source_file="l001.py"),
            _make_valid_entry(id="L002", tier=1, status="Goo", source_file="l002.py"),
            _make_valid_entry(id="L003", tier=0, status="Diamond", source_file="l003.py"),
        ])

        report = _run_json(tmp_root, capsys)

        assert report["total_lambdas"] == 3
        status_dist = report["status_distribution"]
        assert status_dist.get("Diamond") == 2
        assert status_dist.get("Goo") == 1
