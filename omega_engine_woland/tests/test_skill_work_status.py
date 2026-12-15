"""Reported host work progress stays separate from checker-backed verdicts."""

from __future__ import annotations

import hashlib
import json
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)
from omega_engine_woland import runtime
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.skill_run_persistence import persist_skill_run


@pytest.fixture(autouse=True)
def _local_persistence_only(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))

    def no_learning(repo_root, directory, verdict, *, source, runtime_factory=None):
        return None

    monkeypatch.setattr(runtime, "notify_persisted_learning", no_learning)


def _args(tmp_path: Path, task_key: str) -> list[str]:
    novella = tmp_path / "work.md"
    novella.write_text(
        "# Implementation\n\nThe host tools completed the recorded edits.\n", encoding="utf-8"
    )
    return [
        "persist-run",
        "--objective",
        "implement ordinary software work",
        "--task-key",
        task_key,
        "--novella",
        str(novella),
        "--no-digest",
    ]


def _folder(tmp_path: Path, task_key: str) -> Path:
    return tmp_path / "_ic" / "woland" / "runs" / task_key


@pytest.mark.parametrize("work_status", ["completed", "partial", "blocked"])
def test_work_status_cli_seals_progress_without_a_checker(tmp_path: Path, work_status: str) -> None:
    supplied = {
        "changed_paths": ["omega_engine_woland/entrypoints/cli.py"],
        "verification": [{"command": "named check", "outcome": "not_run"}],
        "open_obligations": ["independent review pending"],
    }
    summary_path = tmp_path / "input-summary.json"
    summary_path.write_text(json.dumps(supplied), encoding="utf-8")
    task_key = "work_" + work_status
    assert (
        main(
            [
                *_args(tmp_path, task_key),
                "--work-status",
                work_status,
                "--summary",
                str(summary_path),
            ]
        )
        == 0
    )
    folder = _folder(tmp_path, task_key)
    summary_raw = (folder / "summary.json").read_bytes()
    summary = json.loads(summary_raw)
    receipt = json.loads((folder / "receipt.json").read_bytes())
    assert summary["work_status"] == work_status
    assert summary["terminal_verdict"] == receipt["terminal_verdict"] == "OPEN_RESIDUAL"
    assert summary["authority_effect"] == receipt["authority_effect"] == "None"
    assert summary["checker_receipt"] is None
    assert summary["checker_receipt_sha256"] is None
    assert receipt["summary_sha256"] == hashlib.sha256(summary_raw).hexdigest()
    assert all(summary[key] == value for key, value in supplied.items())
    assert sorted(item.name for item in folder.iterdir() if item.is_file()) == [
        "ddc.jsonl",
        "receipt.json",
        "summary.json",
        "uns.md",
        "uts.jsonl",
    ]


def test_work_status_is_optional_with_default_open_residual(tmp_path: Path) -> None:
    assert main(_args(tmp_path, "no_status")) == 0
    summary = json.loads((_folder(tmp_path, "no_status") / "summary.json").read_bytes())
    assert "work_status" not in summary
    assert summary["terminal_verdict"] == "OPEN_RESIDUAL"


def test_work_status_completed_cannot_replace_checker_evidence(tmp_path: Path, capsys) -> None:
    assert (
        main(
            [
                *_args(tmp_path, "no_checker"),
                "--work-status",
                "completed",
                "--verdict",
                "PASS_TO_MASTER",
            ]
        )
        == 2
    )
    assert "CHECKER_RECEIPT_REQUIRED" in capsys.readouterr().err
    assert not _folder(tmp_path, "no_checker").exists()


def test_work_status_conflicting_summary_refuses_before_persistence(tmp_path: Path, capsys) -> None:
    summary_path = tmp_path / "input-summary.json"
    summary_path.write_text('{"work_status":"blocked"}', encoding="utf-8")
    assert (
        main(
            [
                *_args(tmp_path, "conflict"),
                "--work-status",
                "completed",
                "--summary",
                str(summary_path),
            ]
        )
        == 2
    )
    assert "SUMMARY_KEY_CONFLICT" in capsys.readouterr().err
    assert not _folder(tmp_path, "conflict").exists()
    assert json.loads(summary_path.read_bytes()) == {"work_status": "blocked"}


def test_work_status_identical_summary_is_preserved_without_mutating_input(tmp_path: Path) -> None:
    supplied = {"work_status": "partial", "open_obligations": ["repair compiler"]}
    result = persist_skill_run(
        tmp_path / "output",
        task_key="identical",
        objective="report remaining work",
        verdict="OPEN_RESIDUAL",
        source="host_native_ide",
        novella_md="# Partial work\n",
        created_utc="2026-10-11T00:00:00Z",
        summary=supplied,
        work_status="partial",
        native_support=DefaultNativeOperationPort(),
    )
    assert result.is_ok, result
    summary = json.loads((result.unwrap() / "summary.json").read_bytes())
    assert summary["work_status"] == "partial"
    assert summary["open_obligations"] == ["repair compiler"]
    assert supplied == {"work_status": "partial", "open_obligations": ["repair compiler"]}


@pytest.mark.parametrize("work_status", ["", "PASS_TO_MASTER", True, 1, [], {}])
def test_work_status_invalid_helper_input_refuses_without_output(
    tmp_path: Path, work_status
) -> None:
    output = tmp_path / "output"
    result = persist_skill_run(
        output,
        task_key="invalid",
        objective="report work",
        verdict="OPEN_RESIDUAL",
        source="host_native_ide",
        novella_md="# Work\n",
        created_utc="2026-10-11T00:00:00Z",
        work_status=work_status,
        native_support=DefaultNativeOperationPort(),
    )
    assert result.is_err
    assert result.unwrap_err().code == "WORK_STATUS_INVALID"
    assert not output.exists()


def test_work_status_unknown_cli_value_refuses_without_output(tmp_path: Path) -> None:
    with pytest.raises(SystemExit) as caught:
        main([*_args(tmp_path, "bad_cli"), "--work-status", "authorized"])
    assert caught.value.code == 2
    assert not _folder(tmp_path, "bad_cli").exists()


def test_work_status_existing_run_cannot_be_replaced(tmp_path: Path) -> None:
    args = _args(tmp_path, "duplicate")
    assert main([*args, "--work-status", "partial"]) == 0
    folder = _folder(tmp_path, "duplicate")
    before = {path.name: path.read_bytes() for path in folder.iterdir() if path.is_file()}
    assert main([*args, "--work-status", "completed"]) == 2
    assert {path.name: path.read_bytes() for path in folder.iterdir() if path.is_file()} == before
