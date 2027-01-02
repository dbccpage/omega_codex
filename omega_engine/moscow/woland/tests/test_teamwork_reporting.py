"""Checkpoint publication controls; native rendering is exercised by Rust tests."""
import hashlib
import json
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_woland.infrastructure import teamwork_reporting as reporting
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort


def state(tmp_path):
    record = {"run_id": "report-test", "objective": "Original seed λ", "observations": []}
    run = SimpleNamespace(model_dump=lambda **_: record, work_status="partial", evidence_verdict="OPEN_RESIDUAL")
    path = tmp_path / "state.json"
    path.write_text(json.dumps(record, ensure_ascii=False), encoding="utf-8")
    return path, run


def renderer(operation, **payload):
    if operation == "tape":
        records = json.loads(payload["steps_json"])
        return {"bytes_hex": ("".join(json.dumps({"payload": item}) + "\n" for item in records)).encode().hex()}
    assert operation == "project_run_reports"
    assert payload["source_reference"] == "../state.json"
    raw = payload["history_json"].encode("utf-8")
    return {"novella_md": "# Universal Narrative\nCaptured λ\n", "uts_jsonl": '{"kind":"run_checkpoint"}\n',
            "source_sha256": hashlib.sha256(raw).hexdigest()}


def test_checkpoint_is_idempotent_and_bound_to_saved_source(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    monkeypatch.setattr(reporting, "native_value", renderer)
    result = reporting.checkpoint_reports(path, run)
    assert result["status"] == "MATERIALIZED"
    assert reporting.read_checkpoint_reports(path) == result
    assert reporting.checkpoint_reports(path, run) == result
    assert run.work_status == "partial"
    assert not (tmp_path / "novella.md").exists()
    path.write_text('{"substituted": true}', encoding="utf-8")
    with pytest.raises(ValueError, match="REPORT_SOURCE_CHANGED"):
        reporting.read_checkpoint_reports(path)


def test_failed_pair_publication_is_visible_without_changing_task(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    original = path.read_bytes()
    monkeypatch.setattr(reporting, "native_value", renderer)
    assert reporting.checkpoint_reports(path, run)["status"] == "MATERIALIZED"
    write = reporting._atomic_write

    def fail_uts(path, raw):
        if path.name == "uts.jsonl":
            raise OSError("injected UTS write failure")
        return write(path, raw)

    monkeypatch.setattr(reporting, "_atomic_write", fail_uts)
    result = reporting.checkpoint_reports(path, run)
    assert result["status"] == "REPORTING_FAILED"
    assert result["task_outcome_changed"] is False
    assert path.read_bytes() == original
    with pytest.raises(ValueError, match="REPORTING_INCOMPLETE"):
        reporting.read_checkpoint_reports(path)


def test_changed_view_and_native_failure_do_not_hide_partial_state(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    monkeypatch.setattr(reporting, "native_value", renderer)
    reporting.checkpoint_reports(path, run)
    (path.with_suffix(".reports") / "uns.md").write_text("counterfeit", encoding="utf-8")
    with pytest.raises(ValueError, match="REPORT_PUBLICATION_INCOMPLETE"):
        reporting.read_checkpoint_reports(path)

    def failed(*args, **kwargs):
        raise ValueError("WOLAND_NATIVE_UNAVAILABLE: no binary")

    monkeypatch.setattr(reporting, "native_value", failed)
    result = reporting.checkpoint_reports(path, run)
    assert result["failure_code"] == "WOLAND_NATIVE_UNAVAILABLE"
    assert run.work_status == "partial"


def test_sources_sharing_a_directory_keep_separate_reports(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    other = tmp_path / "other.json"
    other.write_bytes(path.read_bytes())
    monkeypatch.setattr(reporting, "native_value", lambda *a, **k: renderer(*a, **{**k, "source_reference": "../state.json"}))
    first = reporting.checkpoint_reports(path, run)
    second = reporting.checkpoint_reports(other, run)
    assert first["report_directory"] != second["report_directory"]
    assert reporting.read_checkpoint_reports(path)["status"] == "MATERIALIZED"
    assert reporting.read_checkpoint_reports(other)["status"] == "MATERIALIZED"


def test_finalization_uses_durable_root_and_resume_does_not_duplicate_publication(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    durable = tmp_path / "durable"
    monkeypatch.setenv("OMEGA_INTELLIGENCE_ROOT", str(durable))
    published = {}
    writes = []

    def native(operation, **payload):
        if operation == "tape":
            return renderer(operation, **payload)
        if operation == "project_run_reports":
            return renderer(operation, **{**payload, "source_reference": "../state.json"})
        if operation == "run_name":
            return payload["run_key"]
        if operation == "receipt_id_v3":
            return hashlib.sha256(payload["summary_json"].encode()).hexdigest()
        if operation == "persist_v3":
            root = Path(payload["output_dir"])
            assert root == durable / "_ic/woland"
            summary = json.loads(payload["summary_json"])
            assert summary["source_history"] == run.model_dump()
            assert summary["ddc_storage_status"] == "NOT_CAPTURED"
            assert json.loads(payload["steps_json"]) == []
            folder = root / "runs" / payload["run_key"]
            folder.mkdir(parents=True)
            published[str(folder)] = hashlib.sha256(payload["summary_json"].encode()).hexdigest()
            writes.append(folder)
            return str(folder)
        if operation == "verify_reported_bundle":
            return published[payload["run_dir"]]
        pytest.fail("unexpected native operation: " + operation)

    monkeypatch.setattr(reporting, "native_value", native)
    first = reporting.checkpoint_reports(path, run, finalize=True)
    assert first["status"] == "FINALIZED"
    assert reporting.checkpoint_reports(path, run, finalize=True) == first
    assert len(writes) == 1
    run.model_dump()["objective"] = "A resumed task with retained earlier snapshot"
    path.write_text(json.dumps(run.model_dump()), encoding="utf-8")
    resumed = reporting.checkpoint_reports(path, run, finalize=True)
    assert resumed["status"] == "FINALIZED"
    assert resumed["bundle_directory"] != first["bundle_directory"]
    assert len(writes) == 2
    assert writes[0].is_dir()

    wrong_root = reporting.checkpoint_reports(path, run, finalize=True, output_dir=tmp_path / "stranded")
    assert wrong_root["failure_code"] == "WOLAND_OUTPUT_CUSTODY_INVALID"
    assert len(writes) == 2


def test_working_single_tape_retains_observed_actions_and_latest_procedure(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    first = {"run_path": "retained-one", "binding": {"semantic_ddc_root": "first"},
             "steps": [{"letter": "C", "operation_id": "initial"}]}
    final = {"run_path": "retained-final", "binding": {"semantic_ddc_root": "final"},
             "steps": [{"letter": "C", "operation_id": "initial"}, {"letter": "R", "operation_id": "learned"}]}
    run.model_dump()["observations"] = [
        {"action_id": "first", "summary": "Stored actual first procedure", "ddc_program": first},
        {"action_id": "final", "summary": "Stored actual final procedure", "ddc_program": final}]
    path.write_text(json.dumps(run.model_dump()), encoding="utf-8")
    monkeypatch.setattr(reporting, "native_value", renderer)
    result = reporting.checkpoint_reports(path, run)
    assert result["status"] == "MATERIALIZED"
    directory = path.with_suffix(".reports")
    assert set(result["files"]) == {"uns.md", "uts.jsonl", "ddc.jsonl"}
    assert not list(directory.glob("dda*")) and not (directory / "novella.md").exists()
    rows = [json.loads(row)["payload"] for row in (directory / "ddc.jsonl").read_text().splitlines()]
    assert len([row for row in rows if row["record_kind"] == "observed_action"]) == 2
    steps = [row for row in rows if row["record_kind"] == "retained_ddc_step"]
    assert [row["step"] for row in steps] == final["steps"]
    assert all(row["run_path"] == "retained-final" for row in steps)


def test_historical_working_report_marker_retains_legacy_names(tmp_path):
    path, _ = state(tmp_path)
    directory = path.with_suffix(".reports")
    directory.mkdir()
    files = {"novella.md": b"Historical narrative\n", "uts.jsonl": b"{}\n"}
    for name, raw in files.items():
        (directory / name).write_bytes(raw)
    marker = {"schema_version": "omega.woland.reporting-status.v1", "status": "MATERIALIZED",
              "source_file_sha256": hashlib.sha256(path.read_bytes()).hexdigest(),
              "files": {name: hashlib.sha256(raw).hexdigest() for name, raw in files.items()}}
    (directory / "reporting.json").write_text(json.dumps(marker), encoding="utf-8")
    assert reporting.read_checkpoint_reports(path) == marker
    assert not (directory / "uns.md").exists()


def test_upgraded_checkpoint_keeps_old_working_report_bytes(tmp_path, monkeypatch):
    path, run = state(tmp_path)
    directory = path.with_suffix(".reports")
    directory.mkdir()
    legacy = b"Historical UNS bytes\n"
    (directory / "novella.md").write_bytes(legacy)
    marker = b'{"schema_version":"omega.woland.reporting-status.v1"}\n'
    (directory / "reporting.json").write_bytes(marker)
    monkeypatch.setattr(reporting, "native_value", renderer)
    result = reporting.checkpoint_reports(path, run)
    assert result["status"] == "MATERIALIZED"
    assert Path(result["report_directory"]) == path.with_suffix(".reports-v2")
    assert (directory / "novella.md").read_bytes() == legacy
    assert (directory / "reporting.json").read_bytes() == marker
    assert reporting.read_checkpoint_reports(path) == result


def test_unknown_working_report_schema_refuses(tmp_path):
    path, _ = state(tmp_path)
    directory = path.with_suffix(".reports")
    directory.mkdir()
    (directory / "reporting.json").write_text('{"schema_version":"unknown"}', encoding="utf-8")
    with pytest.raises(ValueError, match="REPORT_SCHEMA_UNSUPPORTED"):
        reporting.read_checkpoint_reports(path)


def test_public_persistence_returns_projection_refusal_without_dispatch(tmp_path, monkeypatch):
    from omega_engine_operations.domain.rop.result import Err, Refusal
    from omega_engine_woland.use_cases import persistence
    calls = []

    def unavailable(_native_support, operation, **payload):
        calls.append(operation)
        return Err(Refusal("NATIVE_UNAVAILABLE", "Host missing", "control"))

    monkeypatch.setattr(persistence, "invoke", unavailable)
    result = persistence.persist_bout_run_folder(tmp_path, "missing-host", {}, "seed", [], {}, native_support=DefaultNativeOperationPort())
    assert result.is_err and result.error.code == "NATIVE_UNAVAILABLE"
    assert calls == ["project_run_reports"]
