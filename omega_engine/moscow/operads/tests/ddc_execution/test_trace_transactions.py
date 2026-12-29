"""Process-crash trace transactions and strict custody invariants."""

import base64
import copy
import json
import os
import pickle
import subprocess
import sys
import uuid
from concurrent.futures import ThreadPoolExecutor
from dataclasses import asdict, replace
from pathlib import Path
from threading import Barrier

import pytest

from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import (
    canonical_bytes,
    decode_journal,
    digest,
    journal_bytes,
    report_dict,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import (
    TRACE_CONTROL_NAME,
    TRACE_PENDING_NAME,
    TRACE_LOCK_NAME,
    TRANSACTION_DOMAIN,
)
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_trace_registration import (
    FileTraceRegistration,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_lock import trace_lock
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import FileTraceStorage
from omega_engine.moscow.operads.tests.ddc_execution.trace_test_support import (
    DESCRIPTOR,
    SKILL,
    SIGNATURE,
    SOURCE,
    grant_for,
    layout,
    new_trace,
    record,
    request,
)

PHASES = (
    "journal_published",
    "mirror_0_replaced",
    "mirror_1_replaced",
    "mirror_2_replaced",
    "control_replaced",
    "journal_removed",
    "ack",
)
WORKER_MODULE = "omega_engine.moscow.operads.tests.ddc_execution.trace_crash_worker"
REPO_ROOT = Path(__file__).resolve().parents[5]


def crash(root, action, phase, trace_id, operation_id, *extra):
    result = subprocess.run(
        [
            sys.executable,
            "-B",
            "-m",
            WORKER_MODULE,
            str(root),
            action,
            phase,
            trace_id,
            operation_id,
            *extra,
        ],
        cwd=REPO_ROOT,
        capture_output=True,
        text=True,
        timeout=30,
        close_fds=True,
        check=False,
    )
    assert result.returncode == 73, (result.returncode, result.stdout, result.stderr)


def sidecar(root, name):
    return root / ".agents" / "skills" / SKILL / name


@pytest.mark.parametrize("phase", PHASES)
def test_append_crash_forward_completes_once(tmp_path, phase):
    store, trace_id = new_trace(tmp_path)
    operation_id = str(uuid.uuid4())
    crash(tmp_path, "append", phase, trace_id, operation_id)
    status = store.status(SKILL, trace_id, operation_id)
    assert status.is_ok, status
    assert status.value.state == "COMMITTED"
    assert status.value.report.total_runs == 1
    retried = store.reserve(request(trace_id, operation_id=operation_id))
    assert retried.is_ok and retried.value.grant is None
    assert retried.value.status.record == status.value.record
    assert store.load_trace(SKILL).value.total_runs == 1
    assert not sidecar(tmp_path, TRACE_PENDING_NAME).exists()
    assert sidecar(tmp_path, TRACE_LOCK_NAME).exists()
    assert len({path.read_bytes() for path in store._destinations(SKILL)}) == 1


def test_before_publication_never_commits_an_append(tmp_path):
    store, trace_id = new_trace(tmp_path)
    operation_id = str(uuid.uuid4())
    crash(tmp_path, "append", "before_journal_publish", trace_id, operation_id)
    assert store.status(SKILL, trace_id, operation_id).value.state == "OUTCOME_UNKNOWN"
    assert store.load_trace(SKILL).value.total_runs == 0
    assert store.reserve(request(trace_id, operation_id=operation_id)).value.grant is None


@pytest.mark.parametrize("phase", PHASES)
def test_reservation_recovery_never_reissues_execution_grant(tmp_path, phase):
    store, trace_id = new_trace(tmp_path)
    operation_id = str(uuid.uuid4())
    crash(tmp_path, "reserve", phase, trace_id, operation_id)
    retried = store.reserve(request(trace_id, operation_id=operation_id))
    assert retried.is_ok and retried.value.grant is None
    assert retried.value.status.state == "OUTCOME_UNKNOWN"
    assert store.load_trace(SKILL).value.total_runs == 0


@pytest.mark.parametrize("phase", PHASES)
def test_initialization_recovers_absent_or_proposed_mirrors(tmp_path, phase):
    store = layout(tmp_path)
    trace_id = store.register_trace(SKILL, SIGNATURE, SOURCE).value
    crash(tmp_path, "initialize", phase, trace_id, str(uuid.uuid4()))
    assert store.status(SKILL, trace_id).value.state == "INITIALIZED"
    assert store.load_trace(SKILL).value.total_runs == 0


@pytest.mark.parametrize("phase", PHASES)
def test_known_refusal_survives_process_crash(tmp_path, phase):
    store, trace_id = new_trace(tmp_path)
    operation_id = str(uuid.uuid4())
    before = store._path(SKILL).read_bytes()
    crash(tmp_path, "refusal", phase, trace_id, operation_id)
    outcome = store.status(SKILL, trace_id, operation_id).value
    assert outcome.state == "REFUSED" and outcome.refusal.code == "FIXTURE_REFUSED"
    assert store._path(SKILL).read_bytes() == before


@pytest.mark.parametrize(
    "phase",
    (
        "recovery_mirror_0_replaced",
        "recovery_mirror_1_replaced",
        "recovery_mirror_2_replaced",
        "recovery_control_replaced",
        "recovery_journal_removed",
    ),
)
def test_recovery_itself_can_be_killed_and_restarted(tmp_path, phase):
    store, trace_id = new_trace(tmp_path)
    operation_id = str(uuid.uuid4())
    crash(tmp_path, "append", "journal_published", trace_id, operation_id)
    crash(tmp_path, "recover", phase, trace_id, operation_id)
    assert store.status(SKILL, trace_id, operation_id).value.state == "COMMITTED"
    assert store.load_trace(SKILL).value.total_runs == 1


@pytest.mark.parametrize("phase", ("journal_published", "control_replaced", "journal_removed"))
def test_adoption_preserves_exact_bytes_and_maps_duplicate_legacy_rows(tmp_path, phase):
    store = layout(tmp_path, legacy=True)
    row = asdict(record())
    raw = (json.dumps(report_dict(SKILL, SIGNATURE, [row, row]), indent=3) + "\n").encode()
    for path in store._destinations(SKILL):
        path.write_bytes(raw)
    crash(tmp_path, "adopt", phase, str(uuid.uuid4()), str(uuid.uuid4()), digest(raw))
    status = store.recover(SKILL)
    assert status.is_ok, status
    control = json.loads(sidecar(tmp_path, TRACE_CONTROL_NAME).read_bytes())
    assert len(control["operations"]) == 2
    assert {value["run_index"] for value in control["operations"].values()} == {0, 1}
    for op_id, metadata in control["operations"].items():
        legacy = store.status(SKILL, status.value.trace_id, op_id).unwrap()
        assert (
            legacy.run_index == metadata["run_index"]
            and legacy.run_digest == metadata["run_digest"]
        )
        assert legacy.report.total_runs == 2 and legacy.report_digest == digest(raw)
    assert all(path.read_bytes() == raw for path in store._destinations(SKILL))


def test_missing_history_control_and_issuance_cannot_reinitialize(tmp_path):
    store, trace_id = new_trace(tmp_path)
    for path in store._destinations(SKILL):
        path.unlink()
    assert store.initialize_trace(SKILL, trace_id).is_err
    sidecar(tmp_path, TRACE_CONTROL_NAME).unlink()
    issuance = tmp_path / "omega_engine_operads/registry/trace_issuances" / f"{SKILL}.json"
    issuance.unlink()
    assert store.register_trace(SKILL, SIGNATURE, SOURCE).error.code == "TRACE_PROVISIONING_REPAIR"


def test_missing_baseline_and_unprovisioned_skill_refuse(tmp_path):
    store = layout(tmp_path)
    assert store.initialize_trace(SKILL, str(uuid.uuid4())).is_err
    (tmp_path / "omega_engine_operads/registry/trace_cutover.json").unlink()
    assert store.register_trace(SKILL, SIGNATURE, SOURCE).is_err


def test_legacy_cannot_enter_new_path_and_divergence_is_not_adopted(tmp_path):
    store = layout(tmp_path, legacy=True)
    assert (
        store.register_trace(SKILL, SIGNATURE, SOURCE).error.code
        == "TRACE_LEGACY_REQUIRES_ADOPTION"
    )
    raw = canonical_bytes(report_dict(SKILL, SIGNATURE, []))
    for path in store._destinations(SKILL):
        path.write_bytes(raw)
    store._destinations(SKILL)[1].write_bytes(raw + b"\n")
    assert (
        store.adopt_trace(SKILL, SIGNATURE, SOURCE, digest(raw)).error.code
        == "TRACE_ADOPTION_REFUSED"
    )


def test_concurrent_appends_preserve_every_operation_and_prior_rows(tmp_path):
    store, trace_id = new_trace(tmp_path)
    requests = [request(trace_id, text=f"input-{index}") for index in range(4)]
    grants = [grant_for(store, item) for item in requests]
    with ThreadPoolExecutor(max_workers=4) as pool:
        results = list(
            pool.map(
                lambda pair: FileTraceStorage(tmp_path).append_run(
                    pair[0], record(pair[1].inputs[0].label)
                ),
                zip(grants, requests),
            )
        )
    assert all(result.is_ok for result in results), results
    assert store.load_trace(SKILL).value.total_runs == 4
    statuses = [store.status(SKILL, trace_id, item.operation_id).value for item in requests]
    assert {status.record.inputs[0] for status in statuses} == {
        item.inputs[0].label for item in requests
    }
    assert sorted(status.report.total_runs for status in statuses) == [1, 2, 3, 4]


def test_stale_pinned_evaluation_refuses_without_rerun(tmp_path):
    store, trace_id = new_trace(tmp_path)
    current = store.status(SKILL).value
    pinned = request(
        trace_id,
        descriptor=replace(DESCRIPTOR, history_mode="pinned"),
        expected=current.report_digest,
    )
    first = grant_for(store, pinned)
    second = grant_for(store, request(trace_id))
    assert store.append_run(second, record()).is_ok
    assert store.append_run(first, record()).error.code == "STALE_TRACE_STATE"
    assert store.status(SKILL, trace_id, pinned.operation_id).value.state == "OUTCOME_UNKNOWN"


def test_capacity_accounts_for_every_outstanding_reservation(tmp_path):
    store, trace_id = new_trace(tmp_path)
    reserved = []
    for _ in range(32):
        item = request(trace_id)
        result = store.reserve(item)
        if result.is_err:
            assert result.error.code == "TRACE_CAPACITY"
            break
        reserved.append(item)
    else:
        pytest.fail("Unbounded outstanding reservations were accepted")
    assert len(reserved) > 1
    item = reserved[0]
    state = store.status(SKILL, trace_id, item.operation_id).value
    closed = store.close_unknown(
        SKILL,
        trace_id,
        item.operation_id,
        state.request_digest,
        state.control_digest,
        "operator stops this unknown run",
    )
    assert closed.is_ok and closed.value.refusal.code == "OPERATOR_CLOSED_UNKNOWN"
    assert store.reserve(request(trace_id)).is_ok


def test_operation_conflict_and_one_use_grant(tmp_path):
    store, trace_id = new_trace(tmp_path)
    item = request(trace_id)
    grant = grant_for(store, item)
    assert grant.consume().error.code == "EXECUTION_GRANT_USED"
    assert store.reserve(replace(item, agent_id="different")).error.code == "OPERATION_ID_CONFLICT"
    assert store.record_refusal(grant, TraceError("FAILED", "x" * 10000)).is_ok
    retry = store.reserve(item).value
    assert retry.grant is None and retry.status.state == "REFUSED"


@pytest.mark.parametrize("copier", (copy.copy, copy.deepcopy))
def test_copied_grant_preserves_single_execution_permission(tmp_path, copier):
    store, trace_id = new_trace(tmp_path)
    grant = store.reserve(request(trace_id)).unwrap().grant
    copied = copier(grant)
    assert copied is grant
    assert copied.verify_completion().error.code == "EXECUTION_GRANT_INVALID"
    assert copied.consume().is_ok
    assert grant.consume().error.code == "EXECUTION_GRANT_USED"
    assert copier(grant).consume().error.code == "EXECUTION_GRANT_USED"
    assert grant.verify_completion().is_ok
    assert store.append_run(copied, record()).is_ok


def test_concurrent_copied_grants_authorize_one_evaluator_entry(tmp_path):
    store, trace_id = new_trace(tmp_path)
    item = request(trace_id)
    grant = store.reserve(item).unwrap().grant
    candidates = [copy.copy(grant), copy.deepcopy(grant)] * 4
    barrier = Barrier(len(candidates), timeout=10)
    evaluator_entries = []

    def enter(candidate):
        barrier.wait()
        consumed = candidate.consume()
        if consumed.is_ok:
            evaluator_entries.append(candidate)
        return consumed

    with ThreadPoolExecutor(max_workers=len(candidates)) as pool:
        results = list(pool.map(enter, candidates))
    assert sum(result.is_ok for result in results) == 1
    assert all(result.error.code == "EXECUTION_GRANT_USED" for result in results if result.is_err)
    assert len(evaluator_entries) == 1
    assert store.append_run(evaluator_entries[0], record()).is_ok
    assert store.status(SKILL, trace_id, item.operation_id).unwrap().state == "COMMITTED"
    assert store.load_trace(SKILL).unwrap().total_runs == 1


@pytest.mark.parametrize("protocol", (0, pickle.HIGHEST_PROTOCOL))
@pytest.mark.parametrize("consumed", (False, True))
def test_execution_grants_explicitly_refuse_serialization(tmp_path, protocol, consumed):
    store, trace_id = new_trace(tmp_path)
    grant = store.reserve(request(trace_id)).unwrap().grant
    if consumed:
        assert grant.consume().is_ok
    with pytest.raises(TypeError, match="Execution grants cannot be serialized"):
        pickle.dumps(grant, protocol=protocol)


def test_corrupt_journal_or_unexpected_mirror_preserves_all_bytes(tmp_path):
    store, trace_id = new_trace(tmp_path)
    item = request(trace_id)
    grant = grant_for(store, item)

    def interrupt(phase):
        if phase == "journal_published":
            raise OSError("synthetic interruption")

    store.phase_hook = interrupt
    assert store.append_run(grant, record()).error.code == "TRACE_COMMIT_PENDING"
    paths = [
        *store._destinations(SKILL),
        sidecar(tmp_path, TRACE_CONTROL_NAME),
        sidecar(tmp_path, TRACE_PENDING_NAME),
    ]
    raw = paths[-1].read_bytes()
    paths[-1].write_bytes(raw[:-1] + b',"schema":1}')
    before = [path.read_bytes() for path in paths]
    assert FileTraceStorage(tmp_path).recover(SKILL).is_err
    assert [path.read_bytes() for path in paths] == before
    paths[-1].write_bytes(raw)
    paths[1].write_bytes(b"unexpected evidence")
    before = [path.read_bytes() for path in paths]
    assert FileTraceStorage(tmp_path).recover(SKILL).error.code == "TRACE_RECOVERY_CONFLICT"
    assert [path.read_bytes() for path in paths] == before


def test_self_consistent_transaction_cannot_rewrite_existing_history(tmp_path):
    store, trace_id = new_trace(tmp_path)
    first = grant_for(store, request(trace_id))
    assert store.append_run(first, record()).is_ok
    second = grant_for(store, request(trace_id, text="second"))

    def interrupt(phase):
        if phase == "journal_published":
            raise OSError("stop")

    store.phase_hook = interrupt
    assert store.append_run(second, record("second")).is_err
    path = sidecar(tmp_path, TRACE_PENDING_NAME)
    body = json.loads(path.read_bytes())
    report = json.loads(base64.b64decode(body["proposed_report"]["bytes"]))
    report["runs"][0]["timestamp"] = "rewritten"
    raw = canonical_bytes(report)
    body["proposed_report"] = {"bytes": base64.b64encode(raw).decode(), "sha256": digest(raw)}
    control = json.loads(base64.b64decode(body["proposed_control"]["bytes"]))
    control["report_digest"] = digest(raw)
    for entry in control["operations"].values():
        if entry["state"] == "COMMITTED":
            index = entry["run_index"]
            entry["run_digest"] = digest(canonical_bytes(report["runs"][index]))
            entry["result_report_digest"] = digest(
                canonical_bytes(report_dict(SKILL, SIGNATURE, report["runs"][: index + 1]))
            )
    raw = canonical_bytes(control)
    body["proposed_control"] = {"bytes": base64.b64encode(raw).decode(), "sha256": digest(raw)}
    body.pop("transaction_digest")
    body["transaction_digest"] = digest(TRANSACTION_DOMAIN + canonical_bytes(body))
    assert decode_journal(canonical_bytes(body)).is_err


def test_thread_lock_timeout_is_typed_and_lock_file_is_stable(tmp_path):
    store, _ = new_trace(tmp_path)
    lock = sidecar(tmp_path, TRACE_LOCK_NAME)
    identity = lock.stat().st_ino
    with trace_lock(tmp_path, lock):
        with ThreadPoolExecutor(max_workers=1) as pool:
            result = pool.submit(
                FileTraceStorage(tmp_path, timeout_seconds=0.02).status, SKILL
            ).result()
        assert result.error.code == "TRACE_LOCK_TIMEOUT"
    assert lock.stat().st_ino == identity


def test_hard_linked_mirror_is_rejected(tmp_path):
    store, _ = new_trace(tmp_path)
    mirror = store._destinations(SKILL)[1]
    mirror.unlink()
    os.link(store._path(SKILL), mirror)
    assert store.status(SKILL).error.code == "TRACE_PATH_UNSAFE"


@pytest.mark.skipif(
    not hasattr(os, "fork"), reason="Linux fork contract is not executable on Windows"
)
def test_forked_child_cannot_consume_parent_grant(tmp_path):
    store, trace_id = new_trace(tmp_path)
    grant = store.reserve(request(trace_id)).value.grant
    pid = os.fork()
    if pid == 0:
        os._exit(0 if grant.consume().error.code == "EXECUTION_GRANT_INVALID" else 1)
    _, code = os.waitpid(pid, 0)
    assert os.waitstatus_to_exitcode(code) == 0
    assert grant.consume().is_ok
