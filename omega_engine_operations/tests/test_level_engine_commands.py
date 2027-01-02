"""Installed CLI and receiving-resource boundary checks."""
from __future__ import annotations
import argparse
import hashlib
import json
from pathlib import Path
import pytest
from omega_engine.moscow.symbol_game.entrypoints.cli.level_engine_commands import configure_parser, main
from omega_engine.moscow.symbol_game.infrastructure.reach.resources import registry, reach_root
from omega_engine.moscow.symbol_game.infrastructure.reach.stage_registry import build_bytes
from omega_engine.moscow.symbol_game.infrastructure.adapters.mssn_research.loader import resource
from omega_engine.moscow.symbol_game.infrastructure.reach import resources


def parse(arguments):
    parser=argparse.ArgumentParser()
    configure_parser(parser)
    return parser.parse_args(arguments)


def test_context_flags_work_before_or_after_final_verb():
    first=parse(["--workspace","W","pins","verify"])
    second=parse(["pins","verify","--workspace","W"])
    assert first.workspace == second.workspace == Path("W")


def test_injections_require_explicit_test_only():
    with pytest.raises(SystemExit):
        parse(["injections","--list"])
    assert parse(["injections","--test-only","--list"]).test_only


def test_build_refuses_occupied_output(tmp_path):
    (tmp_path/"evidence").write_bytes(b"preserve")
    assert main(["build","--output-dir",str(tmp_path)]) == 2
    assert (tmp_path/"evidence").read_bytes() == b"preserve"


def test_history_without_workspace_refuses():
    assert main(["reach","replay"]) == 2


def test_historical_stage_registry_encoding_is_unchanged():
    assert build_bytes() == (reach_root("v1")/"registry/stage_registry.json").read_bytes()
    assert len(list((reach_root("v1")/"receipts").rglob("*.json"))) == 108


def test_v2_checker_addresses_preserve_all_checker_bytes():
    legacy=registry("checkers","v1")["checkers"]
    active=registry("checkers","v2")["checkers"]
    assert len(active) == len(legacy) == 101
    for name,entry in active.items():
        assert entry["historical_pin"] == {key:legacy[name][key] for key in ("commit","path","sha256")}
        assert entry["path"].endswith(f"checkers/stage_{entry['level']:03d}.py")
        assert entry["sha256"] == "sha256:" + hashlib.sha256(resource(f"checkers/stage_{entry['level']:03d}.py")).hexdigest()


@pytest.mark.parametrize("mutation", ["swap", "digest"])
def test_active_registry_mutation_refuses_rr_pin(tmp_path, monkeypatch, mutation):
    data = registry("checkers", "v2")
    if mutation == "swap":
        data["checkers"]["stage_000"], data["checkers"]["stage_001"] = data["checkers"]["stage_001"], data["checkers"]["stage_000"]
    else:
        data["checkers"]["stage_000"]["sha256"] = "sha256:" + "0" * 64
    (tmp_path / "registry").mkdir()
    (tmp_path / "registry/checkers.json").write_text(json.dumps(data), encoding="utf-8")
    monkeypatch.setattr(resources, "reach_root", lambda version: tmp_path)
    with pytest.raises(ValueError, match="RR-PIN"):
        registry("checkers", "v2")


def test_active_registry_rejects_swapped_keys_even_with_matching_digest(tmp_path, monkeypatch):
    data = registry("checkers", "v2")
    data["checkers"]["stage_000"], data["checkers"]["stage_001"] = data["checkers"]["stage_001"], data["checkers"]["stage_000"]
    raw = json.dumps(data).encode()
    (tmp_path / "registry").mkdir()
    (tmp_path / "registry/checkers.json").write_bytes(raw)
    pin = resources._active_checker_pin()
    pin["sha256"] = hashlib.sha256(raw).hexdigest()
    monkeypatch.setattr(resources, "reach_root", lambda version: tmp_path)
    monkeypatch.setattr(resources, "_active_checker_pin", lambda: pin)
    with pytest.raises(ValueError, match="RR-PIN"):
        registry("checkers", "v2")
