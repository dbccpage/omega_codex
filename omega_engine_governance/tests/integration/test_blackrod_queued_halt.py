"""Scoped queued-halt warrants through real governance and task stores."""

import hashlib
import hmac
import json
import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing
from dataclasses import replace
from datetime import datetime, timezone
from threading import Barrier, Lock
from types import SimpleNamespace

import pytest

from omega_engine_governance.domain.blackrod_enforcement.queued_halt_warrant import (
    QueuedHaltMandate,
    QueuedHaltRequest,
)
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.infrastructure.blackrod_enforcement.configured_queued_halt_authorizer import (
    ConfiguredQueuedHaltAuthorizer,
    QueuedHaltGrant,
)
from omega_engine_governance.infrastructure.blackrod_enforcement.oeos_queued_halt import (
    OeosQueuedTaskControl,
    OeosTaskReadback,
)
from omega_engine_governance.infrastructure.blackrod_enforcement.sqlite_queued_halt_incident_store import (
    SqliteQueuedHaltIncidentStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.use_cases.blackrod_enforcement.queued_halt_workflow import (
    QueuedHaltWorkflow,
)
from omega_engine_operating_system.domain import TaskStateV1
from omega_engine_operating_system.infrastructure import SqliteTaskStore
from omega_engine_operating_system.tests import test_task_store_service as tasks

NOW = datetime(2026, 10, 11, 12, tzinfo=timezone.utc)
KEY = b"independently configured test authority key"


def _canonical(payload):
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False).encode("utf-8")


def _digest(schema, payload):
    return "sha256:" + hashlib.sha256(schema.encode("utf-8") + b"\0" + _canonical(payload)).hexdigest()


def _task_snapshot(path, task_id=None):
    with closing(sqlite3.connect(path)) as connection:
        clause = "" if task_id is None else " WHERE task_id = ?"
        arguments = () if task_id is None else (task_id,)
        return {
            table: connection.execute(
                f"SELECT * FROM {table}{clause} ORDER BY rowid", arguments
            ).fetchall()
            for table in ("oeos_tasks_v1", "oeos_events_v1", "oeos_outbox_v1")
        }


def _signed_request_payload(mandate, **changes):
    payload = {
        "schema": "oegov-queued-halt-request-v1",
        "action": "CANCEL_QUEUED_TASK",
        "request_id": "halt-request-1",
        "incident_id": "halt-incident-1",
        "delegation_id": mandate.delegation_id,
        "delegation_digest": mandate.canonical_digest,
        "principal_id": mandate.principal_id,
        "task_id": mandate.task_id,
        "expected_version": mandate.expected_version,
        "envelope_digest": mandate.envelope_digest,
        "evidence_digest": tasks.DIGEST_C,
        "expires_at": "2026-10-11T13:00:00.000000Z",
        **changes,
    }
    return {**payload, "signature": hmac.new(KEY, _canonical(payload), hashlib.sha256).hexdigest()}


def _governance_snapshot(path):
    with closing(sqlite3.connect(path)) as connection:
        names = [row[0] for row in connection.execute(
            "SELECT name FROM sqlite_master WHERE type = 'table' AND name NOT LIKE 'sqlite_%' ORDER BY name"
        )]
        return {name: connection.execute(f'SELECT * FROM "{name}" ORDER BY rowid').fetchall() for name in names}


def _workflow(host, **changes):
    return QueuedHaltWorkflow(**{
        "incident_store": host.incidents, "authorizer": host.authorizer,
        "task_control": host.control, "task_readback": host.readback, **changes,
    })


def _forbidden(*args, **kwargs):
    pytest.fail("this request must not dispatch task control")


@pytest.fixture
def host(tmp_path):
    task_path, governance_path = tmp_path / "tasks.sqlite3", tmp_path / "governance.sqlite3"
    uow = SqliteGovernanceUnitOfWork(str(governance_path))
    with uow:
        pass
    uow.close()
    with SqliteTaskStore(task_path) as task_store:
        service, queue, runner = tasks.service(task_store)
        queued = service.submit(tasks.envelope())
        service.submit(tasks.envelope("task-002", "idem-002"))
        mandate = QueuedHaltMandate(
            delegation_id="delegation-1", principal_id="operator-1", task_id="task-001",
            expected_version=queued.version, envelope_digest=queued.envelope.canonical_digest,
            repository="dbccpage/anomalonpy", repository_head_sha="1" * 40,
            policy_digest=tasks.DIGEST_B, human_delegation_ref="owned-test-human-delegation",
            valid_from="2026-10-11T11:00:00.000000Z", expires_at="2026-10-11T14:00:00.000000Z",
            revocation_generation=0,
        )
        yield SimpleNamespace(
            task_path=task_path, governance_path=governance_path, task_store=task_store,
            service=service, queue=queue, runner=runner, queued=queued, mandate=mandate,
            request=QueuedHaltRequest.from_payload(_signed_request_payload(mandate)),
            authorizer=ConfiguredQueuedHaltAuthorizer((QueuedHaltGrant(mandate, KEY),), clock=lambda: NOW),
            incidents=SqliteQueuedHaltIncidentStore(governance_path),
            control=OeosQueuedTaskControl(service), readback=OeosTaskReadback(task_path),
        )


def test_scoped_signed_warrant_observes_real_cancellation_and_preserves_other_task(host):
    other_before = _task_snapshot(host.task_path, "task-002")
    request_payload = _signed_request_payload(host.mandate)
    assert host.request.to_payload() == request_payload
    assert host.request.canonical_digest == _digest("oegov-queued-halt-request-v1", request_payload)
    assert host.mandate.canonical_digest == _digest("oegov-queued-halt-mandate-v1", host.mandate.to_payload())
    result = _workflow(host).execute(host.request)
    assert result.status == "OBSERVED_APPLIED"
    assert result.request == host.request
    assert result.mandate == host.mandate
    assert result.before.state == "QUEUED" and result.before.version == 2
    assert result.after.state == "CANCELLED" and result.after.version == 3
    assert result.after.prefix_tip == result.before.chain_tip
    evidence = {
        "code": "TASK_CANCELLED", "evidence": {
            "cooperative": False, "expected_version": 2,
            "expected_envelope_digest": host.queued.envelope.canonical_digest,
            "request_digest": _digest("oegov-queued-halt-request-v1", request_payload),
        },
    }
    event = json.loads(result.after.cancellation_event_json)
    assert event["payload_digest"] == _digest("omega.oeos.lifecycle-evidence.v1", evidence)
    assert (event["sequence"], event["event_type"], event["from_state"], event["to_state"]) == (
        3, "TASK_CANCELLED", "QUEUED", "CANCELLED"
    )
    with SqliteTaskStore(host.task_path) as reopened:
        assert reopened.load("task-001").state is TaskStateV1.CANCELLED
        assert reopened.events("task-001")[-1].to_canonical() == event
    assert SqliteQueuedHaltIncidentStore(host.governance_path).get(host.request.request_id) == result
    assert _task_snapshot(host.task_path, "task-002") == other_before
    assert host.queue.snapshot() == ("task-002",)
    assert host.runner.calls == []


@pytest.mark.parametrize("variant,code", [
    ("absent", "QUEUED_HALT_DELEGATION_REFUSED"),
    ("revoked", "QUEUED_HALT_DELEGATION_REFUSED"),
    ("expired", "QUEUED_HALT_EXPIRED"),
    ("future", "QUEUED_HALT_NOT_YET_VALID"),
    ("bad-signature", "QUEUED_HALT_AUTHENTICATION_FAILED"),
    ("task", "QUEUED_HALT_SCOPE_MISMATCH"),
    ("version", "QUEUED_HALT_SCOPE_MISMATCH"),
    ("principal", "QUEUED_HALT_SCOPE_MISMATCH"),
    ("envelope", "QUEUED_HALT_SCOPE_MISMATCH"),
])
def test_absent_or_invalid_authority_never_records_intent_or_dispatches(host, monkeypatch, variant, code):
    request, authorizer = host.request, host.authorizer
    if variant == "absent":
        authorizer = ConfiguredQueuedHaltAuthorizer((), clock=lambda: NOW)
    elif variant == "revoked":
        authorizer.revoke(host.mandate.delegation_id)
    elif variant in {"expired", "future"}:
        hour = 15 if variant == "expired" else 10
        authorizer = ConfiguredQueuedHaltAuthorizer(
            (QueuedHaltGrant(host.mandate, KEY),), clock=lambda: NOW.replace(hour=hour)
        )
    else:
        changes = {"task": {"task_id": "task-002"}, "version": {"expected_version": 3},
                   "principal": {"principal_id": "operator-other"}, "envelope": {"envelope_digest": tasks.DIGEST_A}}
        payload = _signed_request_payload(host.mandate, **changes.get(variant, {}))
        if variant == "bad-signature":
            payload["signature"] = "0" * 64
        request = QueuedHaltRequest.from_payload(payload)
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host, authorizer=authorizer).execute(request)
    assert error.value.code == code
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before
    assert host.queue.snapshot() == ("task-001", "task-002")


def test_completed_restart_retry_needs_neither_current_grant_nor_redispatch(host, monkeypatch):
    result = _workflow(host).execute(host.request)
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    monkeypatch.setattr(host.readback, "read", _forbidden)
    reopened = _workflow(host, incident_store=SqliteQueuedHaltIncidentStore(host.governance_path),
                         authorizer=ConfiguredQueuedHaltAuthorizer((), clock=lambda: NOW))
    assert reopened.execute(host.request) == result
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_same_request_key_changed_bytes_refuses_without_dispatch(host, monkeypatch):
    _workflow(host).execute(host.request)
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    changed = QueuedHaltRequest.from_payload(_signed_request_payload(host.mandate, evidence_digest=tasks.DIGEST_A))
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host).execute(changed)
    assert error.value.code == "QUEUED_HALT_REQUEST_CONFLICT"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


@pytest.mark.parametrize("applied", [False, True])
def test_interrupted_durable_intent_is_reconciled_without_redispatch(host, monkeypatch, applied):
    before = host.readback.read("task-001", expected_version=2)
    intent, created = host.incidents.reserve(host.request, host.mandate, before)
    assert created is True and intent.status == "REQUESTED"
    if applied:
        host.control.cancel(host.request)
    task_before = _task_snapshot(host.task_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    result = _workflow(host, incident_store=SqliteQueuedHaltIncidentStore(host.governance_path)).execute(host.request)
    assert result.status == ("OBSERVED_APPLIED" if applied else "UNKNOWN")
    assert _task_snapshot(host.task_path) == task_before
    assert result.before == before


@pytest.mark.parametrize("variant", ["unavailable", "wrong-task"])
def test_failed_independent_readback_stays_unknown_then_reconciles_real_effect(host, monkeypatch, variant):
    original_read = host.readback.read
    calls = []

    def interrupted_read(task_id, *, expected_version):
        calls.append(task_id)
        if len(calls) == 1:
            return original_read(task_id, expected_version=expected_version)
        if variant == "unavailable":
            raise OSError("private disconnected readback detail")
        return original_read("task-002", expected_version=expected_version)

    monkeypatch.setattr(host.readback, "read", interrupted_read)
    result = _workflow(host).execute(host.request)
    assert result.status == "UNKNOWN"
    assert "private disconnected" not in str(result)
    with SqliteTaskStore(host.task_path) as reopened:
        assert reopened.load("task-001").state is TaskStateV1.CANCELLED
    task_before = _task_snapshot(host.task_path)
    monkeypatch.setattr(host.readback, "read", original_read)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    assert _workflow(host).execute(host.request).status == "OBSERVED_APPLIED"
    assert _task_snapshot(host.task_path) == task_before


def test_adapter_return_value_cannot_replace_observed_effect(host, monkeypatch):
    before = _task_snapshot(host.task_path)
    monkeypatch.setattr(host.control, "cancel", lambda request: "claimed-success-without-effect")
    result = _workflow(host).execute(host.request)
    assert result.status == "UNKNOWN"
    assert _task_snapshot(host.task_path) == before
    assert host.queue.snapshot() == ("task-001", "task-002")


def test_unknown_dispatch_exception_is_retained_without_inventing_success(host, monkeypatch):
    before = _task_snapshot(host.task_path)

    def unavailable(request):
        raise RuntimeError("private transport failure")

    monkeypatch.setattr(host.control, "cancel", unavailable)
    result = _workflow(host).execute(host.request)
    assert result.status == "UNKNOWN"
    assert "private transport" not in str(result)
    assert _task_snapshot(host.task_path) == before


def test_real_startup_race_stays_unknown_and_preserves_winner(host, monkeypatch):
    original_cancel = host.control.cancel
    winner = []

    def start_before_cancel(request):
        with SqliteTaskStore(host.task_path) as competing:
            queued = competing.load("task-001")
            started = queued.transition(TaskStateV1.PREFLIGHT,
                occurred_at_utc=host.service._clock(), payload_digest=tasks.DIGEST_A)
            competing.save(started, expected_version=queued.version)
        winner.append(_task_snapshot(host.task_path))
        return original_cancel(request)

    monkeypatch.setattr(host.control, "cancel", start_before_cancel)
    result = _workflow(host).execute(host.request)
    assert result.status == "UNKNOWN"
    assert result.residual_code == "QUEUED_HALT_DISPATCH_UNCONFIRMED"
    assert _task_snapshot(host.task_path) == winner[0]
    assert host.queue.snapshot() == ("task-001", "task-002")


def test_same_key_concurrent_creators_dispatch_only_once(host, monkeypatch):
    stores = [SqliteQueuedHaltIncidentStore(host.governance_path) for _ in range(2)]
    barrier, count_lock, dispatches = Barrier(2), Lock(), []
    original_cancel = host.control.cancel

    def cancel(request):
        with count_lock:
            dispatches.append(request.canonical_digest)
        return original_cancel(request)

    def reserve_after_both_read(original):
        def reserve(request, mandate, before):
            barrier.wait(timeout=10)
            return original(request, mandate, before)
        return reserve

    monkeypatch.setattr(host.control, "cancel", cancel)
    for store in stores:
        monkeypatch.setattr(store, "reserve", reserve_after_both_read(store.reserve))
    workflows = [_workflow(host, incident_store=store) for store in stores]
    with ThreadPoolExecutor(max_workers=2) as pool:
        futures = [pool.submit(workflow.execute, host.request) for workflow in workflows]
        results = [future.result(timeout=15) for future in futures]
    assert dispatches == [host.request.canonical_digest]
    assert {result.status for result in results} <= {"UNKNOWN", "OBSERVED_APPLIED"}
    assert host.incidents.get(host.request.request_id).status == "OBSERVED_APPLIED"
    with SqliteTaskStore(host.task_path) as reopened:
        assert reopened.load("task-001").version == 3
    assert host.queue.snapshot() == ("task-002",)


def test_sqlite_intent_insert_failure_prevents_dispatch_and_allows_later_retry(host, monkeypatch):
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    with closing(sqlite3.connect(host.governance_path)) as connection:
        connection.execute("""
            CREATE TRIGGER block_halt_intent BEFORE INSERT ON queued_halt_incidents
            BEGIN SELECT RAISE(ABORT, 'injected reserve failure'); END
        """)
        connection.commit()
    original_cancel = host.control.cancel
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host).execute(host.request)
    assert error.value.code == "QUEUED_HALT_INCIDENT_CONFLICT"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before
    assert host.queue.snapshot() == ("task-001", "task-002")
    with closing(sqlite3.connect(host.governance_path)) as connection:
        connection.execute("DROP TRIGGER block_halt_intent")
        connection.commit()
    monkeypatch.setattr(host.control, "cancel", original_cancel)
    assert _workflow(host).execute(host.request).status == "OBSERVED_APPLIED"


def test_revocation_after_intent_commit_refuses_before_dispatch(host, monkeypatch):
    original_reserve = host.incidents.reserve
    task_before = _task_snapshot(host.task_path)

    def revoke_after_reserve(request, mandate, before):
        result = original_reserve(request, mandate, before)
        host.authorizer.revoke(mandate.delegation_id)
        return result

    monkeypatch.setattr(host.incidents, "reserve", revoke_after_reserve)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    result = _workflow(host).execute(host.request)
    assert result.status == "REFUSED"
    assert result.residual_code == "QUEUED_HALT_DELEGATION_REFUSED"
    assert _task_snapshot(host.task_path) == task_before
    assert host.incidents.get(host.request.request_id) == result
    assert host.queue.snapshot() == ("task-001", "task-002")


def test_initial_readback_of_wrong_owned_task_refuses_before_intent(host, monkeypatch):
    original_read = host.readback.read
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.readback, "read", lambda task_id, *, expected_version:
                        original_read("task-002", expected_version=expected_version))
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host).execute(host.request)
    assert error.value.code == "QUEUED_HALT_TARGET_MISMATCH"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_retained_request_digest_corruption_refuses_without_redispatch(host, monkeypatch):
    _workflow(host).execute(host.request)
    with closing(sqlite3.connect(host.governance_path)) as connection:
        # Model database-owner tampering after explicitly removing the normal fence.
        connection.execute("DROP TRIGGER queued_halt_incidents_preserve_intent")
        connection.execute("UPDATE queued_halt_incidents SET request_digest = ?", (tasks.DIGEST_A,))
        connection.commit()
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host).execute(host.request)
    assert error.value.code == "INVALID_STORED_QUEUED_HALT_INCIDENT"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_sqlite_trigger_preserves_completed_intent_and_result(host):
    result = _workflow(host).execute(host.request)
    before = _governance_snapshot(host.governance_path)
    with closing(sqlite3.connect(host.governance_path)) as connection:
        with pytest.raises(sqlite3.IntegrityError, match="immutable"):
            connection.execute("UPDATE queued_halt_incidents SET request_digest = ?", (tasks.DIGEST_A,))
        connection.rollback()
    assert _governance_snapshot(host.governance_path) == before
    assert host.incidents.get(host.request.request_id) == result


@pytest.mark.parametrize("changes", [{"chain_tip": tasks.DIGEST_A}, {"state": "QUEUED"}])
def test_selected_final_event_must_match_observed_tip_and_state(host, changes):
    host.control.cancel(host.request)
    after = host.readback.read("task-001", expected_version=2)
    assert after.version == after.expected_version + 1
    with pytest.raises(DomainInvariantError) as error:
        replace(after, **changes)
    assert error.value.code == "INVALID_QUEUED_HALT_OBSERVATION"


@pytest.mark.parametrize("preparation", ["target-cancelled", "auth-revoked", "readback-unavailable"])
def test_identical_completion_after_initial_lookup_returns_retained_result(host, monkeypatch, preparation):
    original_get, original_cancel = host.incidents.get, host.control.cancel
    completed, dispatches = [], []
    other = _workflow(host, incident_store=SqliteQueuedHaltIncidentStore(host.governance_path))

    def cancel(request):
        dispatches.append(request.canonical_digest)
        return original_cancel(request)

    def unavailable_readback(*args, **kwargs):
        raise OSError("readback disconnected after the other caller finished")

    def stale_first_lookup(request_id):
        if not completed:
            assert original_get(request_id) is None
            result = other.execute(host.request)
            completed.append((result, _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)))
            if preparation == "auth-revoked":
                host.authorizer.revoke(host.mandate.delegation_id)
            if preparation == "readback-unavailable":
                monkeypatch.setattr(host.readback, "read", unavailable_readback)
            return None
        return original_get(request_id)

    monkeypatch.setattr(host.control, "cancel", cancel)
    monkeypatch.setattr(host.incidents, "get", stale_first_lookup)
    result = _workflow(host).execute(host.request)
    assert result == completed[0][0]
    assert result.status == "OBSERVED_APPLIED"
    assert dispatches == [host.request.canonical_digest]
    assert _task_snapshot(host.task_path) == completed[0][1]
    assert _governance_snapshot(host.governance_path) == completed[0][2]


@pytest.mark.parametrize("variant", [
    "bool-version", "malformed-digest", "missing-digest", "unknown-action",
    "extra-field", "missing-field", "invalid-expiry",
])
def test_boundary_request_payload_refuses_before_workflow(host, variant):
    payload = _signed_request_payload(host.mandate)
    changes = {
        "bool-version": {"expected_version": True},
        "malformed-digest": {"envelope_digest": "sha256:bad"},
        "unknown-action": {"action": "CANCEL_RUNNING_TASK"},
        "extra-field": {"caller_authority": "all-tasks"},
        "invalid-expiry": {"expires_at": "2026-10-11T13:00:00Z"},
    }
    payload.update(changes.get(variant, {}))
    if variant == "missing-digest":
        del payload["evidence_digest"]
    if variant == "missing-field":
        del payload["signature"]
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    with pytest.raises(DomainInvariantError) as error:
        QueuedHaltRequest.from_payload(payload)
    assert error.value.code == "INVALID_QUEUED_HALT_REQUEST"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


@pytest.mark.parametrize("field", ["revocation_generation", "expected_version"])
def test_boundary_mandate_exact_integer_fields_refuse_boolean(host, field):
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    with pytest.raises(DomainInvariantError) as error:
        QueuedHaltMandate.from_payload({**host.mandate.to_payload(), field: True})
    assert error.value.code == "INVALID_QUEUED_HALT_MANDATE"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_boundary_signed_request_cannot_extend_mandate_expiry(host, monkeypatch):
    request = QueuedHaltRequest.from_payload(_signed_request_payload(
        host.mandate, expires_at="2026-10-11T14:00:00.000001Z"
    ))
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host).execute(request)
    assert error.value.code == "QUEUED_HALT_SCOPE_MISMATCH"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


@pytest.mark.parametrize("changes", [
    {"repository": "owned/other-repository"},
    {"repository_head_sha": "2" * 40},
    {"policy_digest": tasks.DIGEST_A},
])
def test_boundary_valid_authority_for_other_repository_head_or_policy_refuses_target(host, monkeypatch, changes):
    mandate = replace(host.mandate, **changes)
    request = QueuedHaltRequest.from_payload(_signed_request_payload(mandate))
    authorizer = ConfiguredQueuedHaltAuthorizer((QueuedHaltGrant(mandate, KEY),), clock=lambda: NOW)
    assert authorizer.verify(request) == mandate
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host, authorizer=authorizer).execute(request)
    assert error.value.code == "QUEUED_HALT_TARGET_MISMATCH"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_boundary_new_revocation_generation_does_not_admit_old_signed_request(host, monkeypatch):
    new_mandate = replace(host.mandate, revocation_generation=1)
    assert new_mandate.canonical_digest != host.mandate.canonical_digest
    authorizer = ConfiguredQueuedHaltAuthorizer((QueuedHaltGrant(new_mandate, KEY),), clock=lambda: NOW)
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host, authorizer=authorizer).execute(host.request)
    assert error.value.code == "QUEUED_HALT_SCOPE_MISMATCH"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before


def test_boundary_distinct_request_cannot_reuse_incident_id_for_another_task(host, monkeypatch):
    _workflow(host).execute(host.request)
    other_task = host.task_store.load("task-002")
    mandate = replace(host.mandate, delegation_id="delegation-2", task_id="task-002",
                      envelope_digest=other_task.envelope.canonical_digest)
    request = QueuedHaltRequest.from_payload(_signed_request_payload(mandate, request_id="request-2"))
    authorizer = ConfiguredQueuedHaltAuthorizer((QueuedHaltGrant(mandate, KEY),), clock=lambda: NOW)
    task_before, gov_before = _task_snapshot(host.task_path), _governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    with pytest.raises(DomainInvariantError) as error:
        _workflow(host, authorizer=authorizer).execute(request)
    assert error.value.code == "QUEUED_HALT_INCIDENT_CONFLICT"
    assert _task_snapshot(host.task_path) == task_before
    assert _governance_snapshot(host.governance_path) == gov_before
    assert host.queue.snapshot() == ("task-002",)


def test_boundary_interrupted_intent_reconciles_cancellation_with_later_outcome(host, monkeypatch):
    before = host.readback.read("task-001", expected_version=2)
    _, created = host.incidents.reserve(host.request, host.mandate, before)
    assert created is True
    host.control.cancel(host.request)
    current = host.service.record_outcome("task-001", "REVIEWED", tasks.DIGEST_A)
    task_before = _task_snapshot(host.task_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    result = _workflow(host).execute(host.request)
    assert result.status == "OBSERVED_APPLIED"
    assert result.after.version == current.version == 4
    assert json.loads(result.after.cancellation_event_json)["sequence"] == 3
    assert result.after.chain_tip == current.chain_tip
    assert _task_snapshot(host.task_path) == task_before
