"""Malformed protocol data, confined paths, and interrupted provisioning."""

import base64
import copy
import json
import os
import uuid
from dataclasses import asdict

import pytest

from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import (
    _refusal,
    bounded_refusal,
    canonical_bytes,
    decode_journal,
    decode_report,
    digest,
    journal_bytes,
    report_dict,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import (
    JOURNAL_LIMIT,
    REFUSAL_LIMIT,
    REPORT_LIMIT,
    TRACE_CONTROL_NAME,
    TRACE_PENDING_NAME,
    TRANSACTION_DOMAIN,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution import file_trace_registration, trace_storage
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_trace_registration import (
    FileTraceRegistration,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage
from omega_engine.moscow.operads.infrastructure.ddc_execution import trace_lock as lock_module
from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
    SKILL,
    SIGNATURE,
    SOURCE,
    grant_for,
    layout,
    new_trace,
    record,
    request,
)


@pytest.mark.parametrize(
    "message",
    ("ordinary refusal", "\x00" * 2048, "\n\t" * 1024, "\\" * 2048, '"' * 2048, "🦉" * 1024),
)
def test_refusal_budget_includes_json_escaping(message):
    refusal = bounded_refusal(TraceError("X" * 128, message))
    assert len(canonical_bytes(refusal)) <= REFUSAL_LIMIT
    assert 0 < len(refusal["message"].encode("utf-8")) <= 2048
    assert message.startswith(refusal["message"])
    assert refusal["message_digest"] == digest(message.encode("utf-8"))
    assert refusal["truncated"] is (refusal["message"] != message)
    assert _refusal(refusal) == refusal


def test_refusal_message_cannot_be_empty():
    refusal = bounded_refusal(TraceError("KNOWN_REFUSAL", "observed"))
    refusal["message"] = ""
    refusal["message_digest"] = digest(b"")
    with pytest.raises(TraceError, match="Refusal message must not be empty"):
        _refusal(refusal)


def test_refusal_budget_boundary_marks_only_actual_truncation():
    message = "\x00" * 659
    original = {
        "code": "EXACT_EDGE",
        "message": message,
        "message_digest": digest(message.encode("utf-8")),
        "truncated": False,
    }
    assert len(canonical_bytes(original)) == REFUSAL_LIMIT + 1
    refusal = bounded_refusal(TraceError(original["code"], message))
    assert len(canonical_bytes(refusal)) <= REFUSAL_LIMIT
    assert refusal["truncated"] is True
    assert refusal["message"] == message[:-1]
    assert refusal["message_digest"] == original["message_digest"]
    assert _refusal(refusal) == refusal


def _pending_append(root):
    store, trace_id = new_trace(root)
    item = request(trace_id)
    grant = grant_for(store, item)

    def stop(phase):
        if phase == "journal_published":
            raise OSError("interrupted after decision")

    store.phase_hook = stop
    assert store.append_run(grant, record()).error.code == "TRACE_COMMIT_PENDING"
    pending = store._sidecar(SKILL, TRACE_PENDING_NAME)
    return store, trace_id, item, pending, json.loads(pending.read_bytes())


def _sign(body):
    unsigned = {key: value for key, value in body.items() if key != "transaction_digest"}
    body["transaction_digest"] = digest(TRANSACTION_DOMAIN + canonical_bytes(unsigned))
    return canonical_bytes(body)


@pytest.mark.parametrize(
    "field,value",
    [
        ("schema", 2),
        ("schema", True),
        ("kind", "ROLLBACK"),
        ("trace_id", str(uuid.UUID(int=0))),
        ("operation_id", str(uuid.UUID(int=0))),
        ("request_digest", "sha256:" + "0" * 64),
        ("signature", "(Code) -> Audit"),
    ],
)
def test_envelope_changes_fail_even_with_recomputed_digest(tmp_path, field, value):
    store, _, _, pending, body = _pending_append(tmp_path)
    body[field] = value
    pending.write_bytes(_sign(body))
    before = {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}
    assert FileTraceStorage(tmp_path).recover(SKILL).is_err
    assert before == {path: path.read_bytes() for path in tmp_path.rglob("*") if path.is_file()}


@pytest.mark.parametrize(
    "damage",
    (
        "unknown",
        "duplicate",
        "base64",
        "byte_hash",
        "transaction_hash",
        "absent_previous_report",
        "absent_previous_control",
        "surrogate",
        "nonfinite",
    ),
)
def test_strict_journal_codec_refuses_invalid_snapshots(tmp_path, damage):
    _, _, _, _, body = _pending_append(tmp_path)
    if damage == "unknown":
        body["unknown"] = 1
    elif damage == "duplicate":
        assert decode_journal(_sign(body)[:-1] + b',"schema":1}').is_err
        return
    elif damage == "base64":
        body["proposed_report"]["bytes"] += "="
    elif damage == "byte_hash":
        body["proposed_report"]["sha256"] = "sha256:" + "0" * 64
    elif damage == "transaction_hash":
        body["transaction_digest"] = "sha256:" + "0" * 64
        assert decode_journal(canonical_bytes(body)).is_err
        return
    elif damage.startswith("absent_"):
        body[damage.removeprefix("absent_")] = None
    elif damage == "surrogate":
        raw = json.dumps(body).replace(SIGNATURE, "\\ud800").encode()
        assert decode_journal(raw).is_err
        return
    else:
        raw = canonical_bytes(body).replace(b'"schema":1', b'"schema":NaN', 1)
        assert decode_journal(raw).is_err
        return
    assert decode_journal(_sign(body)).is_err


def test_size_limits_apply_before_json_parsing(monkeypatch):
    def forbidden(*args, **kwargs):
        raise AssertionError("Oversized bytes reached JSON parser")

    monkeypatch.setattr(json, "loads", forbidden)
    assert decode_report(b"x" * (REPORT_LIMIT + 1)).error.code == "TRACE_CAPACITY"
    assert decode_journal(b"x" * (JOURNAL_LIMIT + 1)).error.code == "TRACE_CAPACITY"


@pytest.mark.parametrize(
    "damage",
    (
        "duplicate",
        "unknown",
        "aggregate",
        "bool_count",
        "bad_signature",
        "row_refusal",
        "nonfinite",
        "bom",
    ),
)
def test_report_schema_and_aggregates_are_validated(damage):
    row = asdict(record())
    body = report_dict(SKILL, SIGNATURE, [row])
    if damage == "duplicate":
        raw = canonical_bytes(body)[:-1] + b',"runs":[]}'
    elif damage == "bom":
        raw = b"\xef\xbb\xbf" + canonical_bytes(body)
    else:
        if damage == "unknown":
            body["unknown"] = 1
        elif damage == "aggregate":
            body["total_runs"] = 2
        elif damage == "bool_count":
            body["total_runs"] = True
        elif damage == "bad_signature":
            body["signature"] = "(Unknown) -> Diagram"
        elif damage == "row_refusal":
            body["runs"][0]["findings_count"] = 1
        else:
            body["runs"][0]["residual_before"] = 1e999
            raw = json.dumps(body).encode()
            assert decode_report(raw).is_err
            return
        raw = canonical_bytes(body)
    assert decode_report(raw).is_err


def test_missing_control_after_append_decision_is_not_reconstructed(tmp_path):
    store, _, _, pending, _ = _pending_append(tmp_path)
    store._sidecar(SKILL, TRACE_CONTROL_NAME).unlink()
    before = pending.read_bytes()
    result = FileTraceStorage(tmp_path).recover(SKILL)
    assert result.error.code == "TRACE_EVIDENCE_LOST" and pending.read_bytes() == before
    assert not store._sidecar(SKILL, TRACE_CONTROL_NAME).exists()


@pytest.mark.parametrize("stage", ("issuance", "control"))
def test_interrupted_provisioning_never_reallocates_identity(tmp_path, monkeypatch, stage):
    store = layout(tmp_path)
    target = file_trace_registration if stage == "issuance" else trace_storage
    real = target.create_bytes

    def interrupted(root, path, raw):
        path.write_bytes(raw[:19])
        raise OSError("interrupted provisioning")

    monkeypatch.setattr(target, "create_bytes", interrupted)
    assert store.register_trace(SKILL, SIGNATURE, SOURCE).is_err
    index = tmp_path / "omega_engine_operads/registry/trace_issuance_index.json"
    before = index.read_bytes()
    trace_id = json.loads(before)["entries"][SKILL]["trace_id"]
    monkeypatch.setattr(target, "create_bytes", real)
    assert store.register_trace(SKILL, SIGNATURE, SOURCE).error.code == "TRACE_PROVISIONING_REPAIR"
    assert store.initialize_trace(SKILL, trace_id).is_err
    assert index.read_bytes() == before
    assert all(not path.exists() for path in store._destinations(SKILL))
    issuance = tmp_path / "omega_engine_operads/registry/trace_issuances" / f"{SKILL}.json"
    control = store._sidecar(SKILL, TRACE_CONTROL_NAME)
    issuance_raw = issuance.read_bytes() if issuance.exists() else None
    control_raw = control.read_bytes() if control.exists() else None
    repaired = store.repair_provisioning(
        SKILL,
        trace_id,
        digest(before),
        digest(issuance_raw) if issuance_raw is not None else None,
        digest(control_raw) if control_raw is not None else None,
        "restore interrupted synthetic provisioning",
    )
    assert repaired.unwrap() == trace_id
    assert index.read_bytes() == before
    receipts = list(issuance.parent.glob(f"{SKILL}.repair.*.json"))
    assert len(receipts) == 1
    receipt = json.loads(receipts[0].read_bytes())
    if issuance_raw is not None:
        assert base64.b64decode(receipt["previous_issuance"]["bytes"]) == issuance_raw
    if control_raw is not None:
        assert base64.b64decode(receipt["previous_control"]["bytes"]) == control_raw
    assert store.initialize_trace(SKILL, trace_id).is_ok


def test_activation_latch_prevents_repair_from_resetting_lost_history(tmp_path):
    store, trace_id = new_trace(tmp_path)
    for path in store._destinations(SKILL):
        path.unlink()
    store._sidecar(SKILL, TRACE_CONTROL_NAME).unlink()
    registry = tmp_path / "omega_engine_operads/registry"
    (registry / "trace_issuances" / f"{SKILL}.json").unlink()
    index_raw = (registry / "trace_issuance_index.json").read_bytes()
    assert trace_id in json.loads(index_raw)["activated"]
    result = store.repair_provisioning(
        SKILL, trace_id, digest(index_raw), None, None, "lost initialized history"
    )
    assert result.error.code == "TRACE_PROVISIONING_REPAIR"
    assert all(not path.exists() for path in store._destinations(SKILL))
    assert not store._sidecar(SKILL, TRACE_CONTROL_NAME).exists()


def test_activation_before_init_publication_does_not_authorize_reset(tmp_path):
    store = layout(tmp_path)
    trace_id = store.register_trace(SKILL, SIGNATURE, SOURCE).unwrap()

    def fail(phase):
        if phase == "before_journal_publish":
            raise OSError("init not yet published")

    store.phase_hook = fail
    assert store.initialize_trace(SKILL, trace_id).error.code == "TRACE_IO_ERROR"
    registry = tmp_path / "omega_engine_operads/registry"
    index = (registry / "trace_issuance_index.json").read_bytes()
    assert trace_id in json.loads(index)["activated"]
    issuance = (registry / "trace_issuances" / f"{SKILL}.json").read_bytes()
    control = store._sidecar(SKILL, TRACE_CONTROL_NAME).read_bytes()
    assert store.repair_provisioning(
        SKILL, trace_id, digest(index), digest(issuance), digest(control), "no reset"
    ).is_err
    store.phase_hook = None
    assert store.initialize_trace(SKILL, trace_id).is_ok


def test_missing_index_and_cutover_never_reconstruct_new(tmp_path):
    store, trace_id = new_trace(tmp_path)
    registry = tmp_path / "omega_engine_operads/registry"
    for name in ("trace_cutover.json", "trace_issuance_index.json"):
        (registry / name).unlink()
    assert (
        FileTraceRegistration(tmp_path).establish_cutover({}).error.code
        == "TRACE_PROVISIONING_REPAIR"
    )
    assert store.status(SKILL).is_err and store.initialize_trace(SKILL, trace_id).is_err


def test_new_control_disallows_initializing_over_existing_report(tmp_path):
    store = layout(tmp_path)
    trace_id = store.register_trace(SKILL, SIGNATURE, SOURCE).unwrap()
    store._path(SKILL).write_bytes(canonical_bytes(report_dict(SKILL, SIGNATURE, [])))
    assert store.initialize_trace(SKILL, trace_id).is_err


def test_post_publication_typed_failure_reports_commit_pending(tmp_path):
    store, trace_id = new_trace(tmp_path)
    grant = grant_for(store, request(trace_id))

    def fail(phase):
        if phase == "journal_published":
            raise TraceError("TRACE_PATH_UNSAFE", "injected observation failure")

    store.phase_hook = fail
    assert store.append_run(grant, record()).error.code == "TRACE_COMMIT_PENDING"
    store.phase_hook = None
    assert store.recover(SKILL).is_ok


def test_linked_configured_root_is_not_hidden_by_resolve(tmp_path):
    real = tmp_path / "real"
    real.mkdir()
    store, _ = new_trace(real)
    alias = tmp_path / "alias"
    if os.name == "nt":
        import _winapi

        _winapi.CreateJunction(str(real), str(alias))
    else:
        alias.symlink_to(real, target_is_directory=True)
    assert FileTraceStorage(alias).status(SKILL).error.code == "TRACE_PATH_UNSAFE"


def test_linked_mirror_parent_is_rejected(tmp_path):
    store, _ = new_trace(tmp_path)
    directory = tmp_path / ".claude/skills" / SKILL
    moved = tmp_path / "moved-mirror"
    directory.rename(moved)
    if os.name == "nt":
        import _winapi

        _winapi.CreateJunction(str(moved), str(directory))
    else:
        directory.symlink_to(moved, target_is_directory=True)
    assert store.status(SKILL).error.code == "TRACE_PATH_UNSAFE"


def test_os_lock_descriptor_is_not_inheritable(tmp_path):
    path = tmp_path / "stable.lock"
    with lock_module.trace_lock(tmp_path, path):
        assert lock_module._OPEN
        assert all(not os.get_inheritable(fd) for fd in lock_module._OPEN)
    assert not lock_module._OPEN and path.exists()


@pytest.mark.skipif(
    not hasattr(os, "fork"), reason="Linux after-fork lock cleanup is not executable on Windows"
)
def test_after_fork_child_closes_descriptors_without_unlocking_parent(tmp_path):
    path = tmp_path / "stable.lock"
    with lock_module.trace_lock(tmp_path, path):
        child = os.fork()
        if child == 0:
            if lock_module._OPEN:
                os._exit(2)
            try:
                with lock_module.trace_lock(tmp_path, path, timeout=0.05):
                    os._exit(3)
            except TraceError as exc:
                os._exit(0 if exc.code == "TRACE_LOCK_TIMEOUT" else 4)
        _, status = os.waitpid(child, 0)
        assert os.waitstatus_to_exitcode(status) == 0
