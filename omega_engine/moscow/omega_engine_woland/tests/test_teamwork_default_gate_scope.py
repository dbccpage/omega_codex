"""Software runs are scoped by default, and the run report names what is missing.

F3 of the 2026-11-12 Woland review. A selected native host runs the software
scope unless the host opts out with ``--all-native-gates``. The run report counts
unmeasured (HOLD) gates apart from failed ones, through the native census, and
reads the retained missing inputs back unchanged. AuthorityEffect: None.
"""
from __future__ import annotations

import argparse
import json
import os
from pathlib import Path

import pytest

from omega_engine_woland.entrypoints import teamwork_cli
from omega_engine_woland.use_cases.teamwork import run as run_module

SCOPE = teamwork_cli.DEFAULT_SOFTWARE_GATE_SCOPE
BINARY = Path(os.environ.get("OMEGA_SYMBOL_GAME_HOST", "target/oev1rc/debug/omega_symbol_game.exe"))


def _parsed(**values):
    base = {"native_gate_scope": None, "all_native_gates": False, "historical_v3": False, "native_host": None,
            "process_observer_config": None, "kernel_check_config": None, "resource_check_config": None}
    base.update(values)
    return argparse.Namespace(**base)


def _with_host(monkeypatch, path):
    monkeypatch.setattr("omega_engine_woland.infrastructure.teamwork_retinue._default_native_host_path",
                        lambda: path)


def test_a_selected_native_host_gets_the_software_scope(monkeypatch, tmp_path):
    _with_host(monkeypatch, tmp_path / "host")
    assert teamwork_cli._gate_scope(_parsed()) == json.loads(SCOPE.read_text(encoding="utf-8"))
    _with_host(monkeypatch, None)
    assert teamwork_cli._gate_scope(_parsed(native_host=tmp_path / "explicit")) == json.loads(
        SCOPE.read_text(encoding="utf-8"))


def test_no_native_host_opt_out_and_historical_runs_stay_unscoped(monkeypatch, tmp_path):
    _with_host(monkeypatch, None)
    assert teamwork_cli._gate_scope(_parsed()) is None
    _with_host(monkeypatch, tmp_path / "host")
    assert teamwork_cli._gate_scope(_parsed(all_native_gates=True)) is None
    assert teamwork_cli._gate_scope(_parsed(historical_v3=True)) is None


def test_an_explicit_scope_wins_and_conflicts_with_the_opt_out(monkeypatch, tmp_path):
    _with_host(monkeypatch, tmp_path / "host")
    explicit = tmp_path / "scope.json"
    explicit.write_text(json.dumps({"native_intake": []}), encoding="utf-8")
    assert teamwork_cli._gate_scope(_parsed(native_gate_scope=explicit)) == {"native_intake": []}
    with pytest.raises(ValueError, match="NATIVE_GATE_SCOPE_CONFLICT"):
        teamwork_cli._gate_scope(_parsed(native_gate_scope=explicit, all_native_gates=True))


def test_the_cli_refuses_both_an_explicit_scope_and_the_opt_out(tmp_path, capsys):
    from omega_engine_woland.entrypoints.cli import main

    scope = tmp_path / "scope.json"
    scope.write_text("{}", encoding="utf-8")
    state = tmp_path / "never-created.json"
    assert main(["teamwork", "start", "--objective", "Scoped task", "--state", str(state),
                 "--native-gate-scope", str(scope), "--all-native-gates", "--checker-id", "unused.v1",
                 "--check-command", "python", "-c", "raise SystemExit(0)"]) == 2
    assert "NATIVE_GATE_SCOPE_CONFLICT" in capsys.readouterr().out
    assert not state.exists()


def test_missing_input_rows_keep_only_rows_that_name_absent_witnesses():
    inputs = {"rows": [
        {"gate_id": "A", "status": "HOLD", "refusal_code": "GATE_WITNESS_UNMEASURED",
         "missing_inputs": ["prompt_text"], "reason": "absent", "evidence_grade": "x"},
        {"gate_id": "B", "status": "PASS", "refusal_code": None, "missing_inputs": [], "reason": "ok"},
    ]}
    assert run_module._missing_input_rows(inputs) == [
        {"gate_id": "A", "status": "HOLD", "refusal_code": "GATE_WITNESS_UNMEASURED",
         "missing_inputs": ["prompt_text"], "reason": "absent"}]
    assert run_module._missing_input_rows(None) is None


@pytest.mark.skipif(not BINARY.is_file(), reason="native host binary not built")
def test_the_native_census_counts_unmeasured_apart_from_failed():
    from omega_engine_woland.domain.native_gate_check import native_gate_residual_census

    census = native_gate_residual_census({
        "required": ["A", "B", "C", "D", "E"], "missing": ["E"],
        "outcomes": {"A": "PASS", "B": "HOLD", "C": "REFUSE", "D": "UNAVAILABLE"}})
    assert census["schema_version"] == "woland.native-gate-residual-census.v1"
    assert (census["pass_count"], census["unmeasured_count"], census["fail_count"],
            census["unavailable_count"], census["not_run_count"]) == (1, 1, 1, 1, 1)
    assert census["authority_effect"] == "None"


OBSERVER_CONFIGS = {
    "process": ({"process_observer_config": Path("process.json")}, {"PFP-15-JEREMY", "PFP-20-APHRANIUS"}),
    "kernel": ({"kernel_check_config": Path("kernel.json")}, {"PFP-07-THE-MASTER"}),
    "resource": ({"resource_check_config": Path("resource.json")}, {"PFP-22-RATSLAYER"}),
}


def _check(**configured):
    from types import SimpleNamespace

    return SimpleNamespace(process_observer=configured.get("process_observer_config"),
                           kernel_check=configured.get("kernel_check_config"),
                           resource_check=configured.get("resource_check_config"))


@pytest.mark.parametrize("kind", sorted(OBSERVER_CONFIGS))
def test_the_default_scope_keeps_each_configured_observer(monkeypatch, tmp_path, kind):
    """Review of #1636 (P2): the default scope refused every configured observer."""
    from omega_engine_woland.domain.native_gate_check import (
        OBSERVER_SCOPE_PHASES, _scope_excludes_configured)

    _with_host(monkeypatch, tmp_path / "host")
    configured, gates = OBSERVER_CONFIGS[kind]
    scope = teamwork_cli._gate_scope(_parsed(**configured))
    check = _check(**configured)
    check.gate_scope = scope
    assert not _scope_excludes_configured(check)
    software = json.loads(SCOPE.read_text(encoding="utf-8"))
    for phase in OBSERVER_SCOPE_PHASES:
        assert set(scope[phase]) == set(software[phase]) | gates
    for phase in set(software) - set(OBSERVER_SCOPE_PHASES):
        assert scope[phase] == software[phase]


def test_all_three_observers_together_widen_the_default_scope_in_gate_order(monkeypatch, tmp_path):
    from omega_engine_woland.domain.native_gate_check import NATIVE_GATE_IDS, _scope_excludes_configured

    _with_host(monkeypatch, tmp_path / "host")
    configured = {key: value for config, _gates in OBSERVER_CONFIGS.values() for key, value in config.items()}
    scope = teamwork_cli._gate_scope(_parsed(**configured))
    check = _check(**configured)
    check.gate_scope = scope
    assert not _scope_excludes_configured(check)
    for gates in scope.values():
        assert list(gates) == [gate for gate in NATIVE_GATE_IDS if gate in gates]


@pytest.mark.parametrize("kind", sorted(OBSERVER_CONFIGS))
def test_an_explicit_scope_is_never_widened_and_still_refused(monkeypatch, tmp_path, kind):
    from omega_engine_woland.domain.native_gate_check import _scope_excludes_configured

    _with_host(monkeypatch, tmp_path / "host")
    configured, _gates = OBSERVER_CONFIGS[kind]
    explicit = tmp_path / "scope.json"
    explicit.write_bytes(SCOPE.read_bytes())
    scope = teamwork_cli._gate_scope(_parsed(native_gate_scope=explicit, **configured))
    assert scope == json.loads(SCOPE.read_text(encoding="utf-8"))
    check = _check(**configured)
    check.gate_scope = scope
    assert _scope_excludes_configured(check)
