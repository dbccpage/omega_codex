"""Unit tests for anomalon_kernel.courage.application.govern."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path
from unittest.mock import patch

import pytest

from anomalon_kernel.courage.application.govern import (
    run,
    _LAMBDA_SCHEMA_REQUIRED,
    _VALID_STATUSES,
)
from anomalon_kernel.courage.infrastructure.configuration import Paths


# ---------------------------------------------------------------------------
# Helpers
# ---------------------------------------------------------------------------

def _registry_path(tmp_root: Path) -> Path:
    """Return the lambda_registry.jsonl path under tmp_root."""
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
    """Return the hardened lambdas directory under tmp_root."""
    return (
        tmp_root
        / "anomalon_kernel"
        / "courage"
        / ".intelligence"
        / ".knowledge"
        / ".hardened_lambdas"
    )


def _adjacency_path(tmp_root: Path) -> Path:
    """Return the adjacency graph path under tmp_root."""
    return (
        tmp_root
        / "anomalon_kernel"
        / "omega_core"
        / ".codex"
        / "lookup"
        / "lambda_adjacency_graph.json"
    )


def _write_registry(tmp_root: Path, entries: list[dict | str]) -> None:
    """Write entries (dicts become JSON lines, strings written as-is) to the registry."""
    reg = _registry_path(tmp_root)
    reg.parent.mkdir(parents=True, exist_ok=True)
    lines = []
    for entry in entries:
        if isinstance(entry, dict):
            lines.append(json.dumps(entry, ensure_ascii=False))
        else:
            lines.append(entry)
    reg.write_text("\n".join(lines) + "\n", encoding="utf-8")


def _make_valid_entry(**overrides) -> dict:
    """Create a valid registry entry with optional overrides."""
    base = {
        "id": "L001",
        "name": "Test Lambda",
        "tier": 0,
        "domain": "physics",
        "status": "Diamond",
        "source_file": "l001.py",
        "substrate": "Python",
    }
    base.update(overrides)
    return base


def _make_patched_paths_cls(tmp_root: Path):
    """Return a Paths subclass whose _courage points into tmp_root.

    The govern module creates ``Paths(root)`` internally.  The real ``__init__``
    resolves ``_courage`` from ``__file__`` (the installed package path) which
    is not under ``tmp_root``.  This factory produces a drop-in replacement
    that redirects ``_courage`` so that ``hardened_lambdas_dir``,
    ``lambda_registry``, etc. resolve inside the temporary directory tree.
    """
    courage_dir = tmp_root / "anomalon_kernel" / "courage"

    class _TestPaths(Paths):
        def __init__(self, root=None):
            super().__init__(root)
            self._courage = courage_dir

    return _TestPaths


def _run_json(tmp_root: Path, capsys) -> dict:
    """Run govern with --json flag and return parsed JSON report.

    Replaces the ``Paths`` class inside the govern module so that
    courage-relative paths (lambda_registry, hardened_lambdas_dir) resolve
    inside ``tmp_root`` rather than the real installed package directory.
    """
    patched_cls = _make_patched_paths_cls(tmp_root)
    with patch("anomalon_kernel.courage.application.govern.Paths", patched_cls):
        run(tmp_root, ["--json"])
    captured = capsys.readouterr()
    return json.loads(captured.out)


# ---------------------------------------------------------------------------
# Tests
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_valid_registry_no_errors(tmp_root: Path, capsys) -> None:
    """A clean registry with all required fields and a valid status produces 0 errors."""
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
    # No issues with these rules
    rules = {issue["rule"] for issue in report["issues"]}
    assert "SCHEMA_MISSING_FIELD" not in rules
    assert "INVALID_STATUS" not in rules
    assert "DUPLICATE_ID" not in rules


@pytest.mark.unit
def test_missing_required_fields(tmp_root: Path, capsys) -> None:
    """An entry missing the 'id' field triggers SCHEMA_MISSING_FIELD."""
    entry = _make_valid_entry()
    del entry["id"]

    _write_registry(tmp_root, [entry])

    report = _run_json(tmp_root, capsys)

    schema_issues = [i for i in report["issues"] if i["rule"] == "SCHEMA_MISSING_FIELD"]
    assert len(schema_issues) >= 1
    assert "id" in schema_issues[0]["message"]


@pytest.mark.unit
def test_invalid_status(tmp_root: Path, capsys) -> None:
    """An entry with status='BadStatus' triggers INVALID_STATUS warning."""
    _write_registry(tmp_root, [
        _make_valid_entry(status="BadStatus"),
    ])

    report = _run_json(tmp_root, capsys)

    status_issues = [i for i in report["issues"] if i["rule"] == "INVALID_STATUS"]
    assert len(status_issues) >= 1
    assert status_issues[0]["severity"] == "WARN"
    assert "BadStatus" in status_issues[0]["message"]


@pytest.mark.unit
def test_invalid_tier_type(tmp_root: Path, capsys) -> None:
    """An entry with tier='string' triggers INVALID_TIER error."""
    _write_registry(tmp_root, [
        _make_valid_entry(tier="string"),
    ])

    report = _run_json(tmp_root, capsys)

    tier_issues = [i for i in report["issues"] if i["rule"] == "INVALID_TIER"]
    assert len(tier_issues) >= 1
    assert tier_issues[0]["severity"] == "ERROR"
    assert "str" in tier_issues[0]["message"]


@pytest.mark.unit
def test_duplicate_id(tmp_root: Path, capsys) -> None:
    """Two entries with the same ID trigger DUPLICATE_ID error."""
    _write_registry(tmp_root, [
        _make_valid_entry(id="L042", name="First"),
        _make_valid_entry(id="L042", name="Second"),
    ])

    report = _run_json(tmp_root, capsys)

    dup_issues = [i for i in report["issues"] if i["rule"] == "DUPLICATE_ID"]
    assert len(dup_issues) >= 1
    assert dup_issues[0]["severity"] == "ERROR"
    assert report["duplicate_ids"] >= 1


@pytest.mark.unit
def test_missing_source_file(tmp_root: Path, capsys) -> None:
    """A source_file pointing to a nonexistent file triggers MISSING_SOURCE."""
    _write_registry(tmp_root, [
        _make_valid_entry(source_file="nonexistent_lambda.py"),
    ])

    report = _run_json(tmp_root, capsys)

    missing_issues = [i for i in report["issues"] if i["rule"] == "MISSING_SOURCE"]
    assert len(missing_issues) >= 1
    assert missing_issues[0]["severity"] == "WARN"
    assert "nonexistent_lambda.py" in missing_issues[0]["message"]
    assert report["missing_sources"] >= 1


@pytest.mark.unit
def test_malformed_json_line(tmp_root: Path, capsys) -> None:
    """A broken JSON line triggers JSON_PARSE error."""
    _write_registry(tmp_root, [
        _make_valid_entry(id="L001"),
        "{this is not valid json!!!",
    ])

    report = _run_json(tmp_root, capsys)

    parse_issues = [i for i in report["issues"] if i["rule"] == "JSON_PARSE"]
    assert len(parse_issues) >= 1
    assert parse_issues[0]["severity"] == "ERROR"


@pytest.mark.unit
def test_content_hash_mismatch(tmp_root: Path, capsys) -> None:
    """A wrong content_hash triggers HASH_MISMATCH warning."""
    source = _hardened_dir(tmp_root) / "l099.py"
    source.parent.mkdir(parents=True, exist_ok=True)
    file_content = b"# real lambda content\n"
    source.write_bytes(file_content)

    correct_hash = hashlib.sha256(file_content).hexdigest()
    wrong_hash = "0" * 64  # definitely wrong
    assert wrong_hash != correct_hash

    _write_registry(tmp_root, [
        _make_valid_entry(
            id="L099",
            source_file="l099.py",
            content_hash=wrong_hash,
        ),
    ])

    report = _run_json(tmp_root, capsys)

    hash_issues = [i for i in report["issues"] if i["rule"] == "HASH_MISMATCH"]
    assert len(hash_issues) >= 1
    assert hash_issues[0]["severity"] == "WARN"
    assert report["hash_mismatches"] >= 1


@pytest.mark.unit
def test_adjacency_dangling_edge(tmp_root: Path, capsys) -> None:
    """An edge pointing to a nonexistent node triggers ADJ_DANGLING."""
    # Create a minimal valid registry so the function proceeds to adjacency checks.
    source = _hardened_dir(tmp_root) / "l001.py"
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text("# lambda", encoding="utf-8")

    _write_registry(tmp_root, [
        _make_valid_entry(id="L001", source_file="l001.py"),
    ])

    # Create an adjacency graph with a dangling edge.
    adj = _adjacency_path(tmp_root)
    adj.parent.mkdir(parents=True, exist_ok=True)
    adj.write_text(json.dumps({
        "LambdaUniverse": {
            "L001": {
                "edges_to": ["L999"],
            },
        },
    }), encoding="utf-8")

    report = _run_json(tmp_root, capsys)

    adj_issues = [i for i in report["issues"] if i["rule"] == "ADJ_DANGLING"]
    assert len(adj_issues) >= 1
    assert "L999" in adj_issues[0]["message"]
    assert report["adjacency_issues"] >= 1


@pytest.mark.unit
def test_tier_distribution(tmp_root: Path, capsys) -> None:
    """The JSON report counts tiers correctly."""
    source = _hardened_dir(tmp_root) / "l001.py"
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text("# stub", encoding="utf-8")

    source2 = _hardened_dir(tmp_root) / "l002.py"
    source2.write_text("# stub", encoding="utf-8")

    source3 = _hardened_dir(tmp_root) / "l003.py"
    source3.write_text("# stub", encoding="utf-8")

    _write_registry(tmp_root, [
        _make_valid_entry(id="L001", tier=0, source_file="l001.py"),
        _make_valid_entry(id="L002", tier=1, source_file="l002.py"),
        _make_valid_entry(id="L003", tier=0, source_file="l003.py"),
    ])

    report = _run_json(tmp_root, capsys)

    tier_dist = report["tier_distribution"]
    # json.dumps converts int keys to strings.
    assert tier_dist.get("0", tier_dist.get(0)) == 2
    assert tier_dist.get("1", tier_dist.get(1)) == 1


@pytest.mark.unit
def test_status_distribution(tmp_root: Path, capsys) -> None:
    """The JSON report counts statuses correctly."""
    source = _hardened_dir(tmp_root) / "l001.py"
    source.parent.mkdir(parents=True, exist_ok=True)
    source.write_text("# stub", encoding="utf-8")

    source2 = _hardened_dir(tmp_root) / "l002.py"
    source2.write_text("# stub", encoding="utf-8")

    source3 = _hardened_dir(tmp_root) / "l003.py"
    source3.write_text("# stub", encoding="utf-8")

    _write_registry(tmp_root, [
        _make_valid_entry(id="L001", status="Diamond", source_file="l001.py"),
        _make_valid_entry(id="L002", status="Goo", source_file="l002.py"),
        _make_valid_entry(id="L003", status="Diamond", source_file="l003.py"),
    ])

    report = _run_json(tmp_root, capsys)

    status_dist = report["status_distribution"]
    assert status_dist["Diamond"] == 2
    assert status_dist["Goo"] == 1
