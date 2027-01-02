"""Falsifiable package-retirement and source-custody checks. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys

import pytest

from omega_engine_operations.use_cases.verification import woland_consolidation as gate


def test_real_migration_covers_the_entire_pinned_research_tree():
    manifest = json.loads((gate.REPO_ROOT / gate.MANIFEST).read_text(encoding="utf-8"))
    assert len(manifest["entries"]) == 108
    assert sum(row["destination"] is None for row in manifest["entries"]) == 2
    assert gate.verify(gate.REPO_ROOT, manifest) == []


def test_documented_cli_boots_without_an_alias_bootstrap():
    result = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            "omega_engine.moscow.woland.entrypoints.research.plan_cli",
            "programs",
        ],
        cwd=gate.REPO_ROOT,
        capture_output=True,
        text=True,
        encoding="utf-8",
        timeout=30,
        check=False,
    )
    assert result.returncode == 0, result.stdout + result.stderr
    assert result.stdout.startswith("programs: ")
    programs = set(result.stdout.removeprefix("programs: ").strip().split(", "))
    assert len(programs) == 14
    assert {"engine", "qm", "software", "foc-po"} <= programs


@pytest.mark.parametrize(
    "statement",
    [
        "import omega_engine_agentic_research_swarm.domain.job",
        "from omega_engine_agentic_research_swarm_host import job",
        "importlib.import_module('oears_host.job')",
        "__import__('omega_engine.omega_engine_agentic_research_swarm')",
        "from omega_engine_agentic_woland_swarm import runtime",
        "from omega_engine import omega_engine_agentic_research_swarm",
        "from omega_engine import omega_engine_agentic_woland_swarm",
        "import omega_engine.omega_engine_agentic_woland_swarm",
        "from omega_engine.moscow.woland.domain.research import live_residual",
        "from omega_engine.moscow.woland.domain.research.live_residual import LiveResidualDriver",
        "importlib.import_module('omega_engine.moscow.woland.domain.research.live_residual')",
    ],
)
def test_actual_legacy_import_syntax_is_rejected(statement):
    findings = gate.legacy_imports(statement, "consumer.py")
    assert len(findings) == 1
    assert findings[0].startswith("consumer.py:1: retired import ")


def test_historical_names_are_not_blanket_banned():
    source = """
from omega_engine.moscow.woland.domain.research.job import JobState
from omega_engine.moscow.woland.domain.providers.types import Provider
historical_scope = "omega_engine_agentic_research_swarm"
"""
    assert gate.legacy_imports(source, "consumer.py") == []


def test_empty_source_census_is_a_refusal(monkeypatch, tmp_path):
    monkeypatch.setattr(gate, "git", lambda *args: b"")
    with pytest.raises(ValueError, match="empty original research census"):
        gate.census(tmp_path)


def test_unknown_source_has_no_silent_disposition():
    with pytest.raises(ValueError, match="unmapped"):
        gate.destination(gate.OLD_ROOT + "/unknown/payload.py")
    with pytest.raises(ValueError, match="not a research source"):
        gate.destination("unrelated/file.py")


def test_missing_changed_restored_and_tampered_inputs_are_detected(
    monkeypatch, tmp_path
):
    source = gate.OLD_ROOT + "/program_profiles/demo.yaml"
    target = gate.destination(source)
    payload = b"program: demo\r\n"
    row = {
        "source": source,
        "destination": target,
        "source_sha256": hashlib.sha256(payload).hexdigest(),
    }
    manifest = {"entries": [row]}
    monkeypatch.setattr(gate, "census", lambda root: manifest)
    monkeypatch.setattr(gate, "git", lambda *args: b"")
    assert gate.verify(tmp_path, manifest) == [f"missing migrated file: {target}"]
    path = tmp_path / target
    path.parent.mkdir(parents=True)
    path.write_bytes(payload)
    assert gate.verify(tmp_path, manifest) == []
    path.write_bytes(b"program: substituted\n")
    assert gate.verify(tmp_path, manifest) == [
        f"profile data changed without data migration: {target}"
    ]
    path.write_bytes(payload)
    old = tmp_path / source
    old.parent.mkdir(parents=True)
    old.write_bytes(payload)
    assert gate.verify(tmp_path, manifest) == [f"retired source remains: {source}"]
    assert "migration manifest differs from pinned source census" in gate.verify(
        tmp_path, {"entries": []}
    )


@pytest.mark.parametrize(
    "name",
    [
        gate.OLD_ROOT + "/resurrected.py",
        "oears_host.py",
        "omega_engine/omega_engine_agentic_woland_swarm/__init__.py",
    ],
)
def test_restored_unmapped_old_package_file_is_detected(monkeypatch, tmp_path, name):
    manifest = {"entries": []}
    monkeypatch.setattr(gate, "census", lambda root: manifest)
    monkeypatch.setattr(gate, "git", lambda *args: name.encode() + b"\0")
    path = tmp_path / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text('"""An unwanted new legacy module."""\n', encoding="utf-8")
    assert gate.verify(tmp_path, manifest) == [f"retired package file: {name}"]


def test_unaccounted_missing_source_cannot_silently_disappear(monkeypatch, tmp_path):
    manifest = {"entries": []}
    monkeypatch.setattr(gate, "census", lambda root: manifest)
    monkeypatch.setattr(gate, "git", lambda *args: b"consumer.py\0")
    assert gate.verify(tmp_path, manifest) == [
        "listed source is not a readable file: consumer.py"
    ]
