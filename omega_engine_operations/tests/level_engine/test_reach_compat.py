"""The compatibility surface can check v1 history but cannot rewrite it."""

from pathlib import Path

import pytest

from omega_engine.moscow.symbol_game.infrastructure.reach import cli


def test_registry_alias_checks_without_rewriting(tmp_path: Path, monkeypatch):
    registry = tmp_path / "registry" / "stage_registry.json"
    registry.parent.mkdir()
    registry.write_bytes(b'{"fixture": true}\n')
    monkeypatch.setattr(cli, "reach_root", lambda: tmp_path)
    monkeypatch.setattr(cli.stage_registry, "build_bytes", lambda: registry.read_bytes())
    original = registry.read_bytes()
    assert cli.main(["registry", "--check", "--workspace", str(tmp_path)]) == 0
    assert registry.read_bytes() == original
    monkeypatch.setattr(cli.stage_registry, "build_bytes", lambda: b'{"fixture": false}\n')
    assert cli.main(["registry-check", "--workspace", str(tmp_path)]) == 1
    assert registry.read_bytes() == original


@pytest.mark.parametrize("arguments", [["registry", "--write"], ["ledger", "--write"], ["check", "record.json", "--store"]])
def test_legacy_evidence_writes_have_no_cli_route(tmp_path: Path, arguments):
    with pytest.raises(SystemExit) as refusal:
        cli.main([*arguments, "--workspace", str(tmp_path)])
    assert refusal.value.code == 2
    assert list(tmp_path.iterdir()) == []
