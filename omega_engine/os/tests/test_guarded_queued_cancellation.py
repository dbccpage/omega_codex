"""Durable, conditional queued cancellation through the real task service."""

import hashlib
import json
import sqlite3
from contextlib import closing

import pytest

from omega_engine_operating_system.application import TaskServiceError, TaskStoreError
from omega_engine_operating_system.domain import (
    TaskAggregateV1,
    TaskInvariantError,
    TaskStateV1,
)
from omega_engine_operating_system.infrastructure import SqliteTaskStore
from omega_engine_operating_system.tests import test_task_store_service as fixtures


def _snapshot(path, task_id=None):
    with closing(sqlite3.connect(path)) as connection:
        where = "" if task_id is None else " WHERE task_id = ?"
        values = () if task_id is None else (task_id,)
        return {
            table: connection.execute(
                f"SELECT * FROM {table}{where} ORDER BY rowid", values
            ).fetchall()
            for table in ("oeos_tasks_v1", "oeos_events_v1", "oeos_outbox_v1")
        }


def _command(queued):
    return {
        "expected_version": queued.version,
        "expected_envelope_digest": queued.envelope.canonical_digest,
        "request_digest": fixtures.DIGEST_C,
    }


def _payload_digest(command):
    payload = {"code": "TASK_CANCELLED", "evidence": {"cooperative": False, **command}}
    encoded = json.dumps(
        payload, sort_keys=True, separators=(",", ":"), ensure_ascii=False
    ).encode("utf-8")
    return "sha256:" + hashlib.sha256(
        b"omega.oeos.lifecycle-evidence.v1\x00" + encoded
    ).hexdigest()


def _forbidden(*args, **kwargs):
    pytest.fail("refusal or historical replay reached an effectful collaborator")


@pytest.fixture
def tasks(tmp_path):
    path = tmp_path / "tasks.sqlite3"
    with SqliteTaskStore(path) as store:
        service, queue, runner = fixtures.service(store)
        queued = service.submit(fixtures.envelope())
        service.submit(fixtures.envelope("task-002", "idem-002"))
        yield path, store, service, queue, runner, queued


def test_guarded_cancel_persists_one_bound_event_and_preserves_other_task(tmp_path):
    path = tmp_path / "tasks.sqlite3"
    with SqliteTaskStore(path) as store:
        service, queue, runner = fixtures.service(store)
        queued = service.submit(fixtures.envelope())
        service.submit(fixtures.envelope("task-002", "idem-002"))
        before = _snapshot(path)
        other_before = _snapshot(path, "task-002")
        command = _command(queued)
        cancelled = service.cancel_queued("task-001", **command)
        assert cancelled.state is TaskStateV1.CANCELLED
        assert cancelled.version == queued.version + 1
        assert cancelled.events[:-1] == queued.events
        event = cancelled.events[-1]
        assert (event.sequence, event.event_type, event.from_state, event.to_state) == (
            3, "TASK_CANCELLED", TaskStateV1.QUEUED, TaskStateV1.CANCELLED
        )
        assert event.payload_digest == _payload_digest(command)
        assert cancelled.cancellation_requested is False
        assert queue.snapshot() == ("task-002",)
        assert runner.calls == []
        assert _snapshot(path, "task-002") == other_before
        after = _snapshot(path)
        for table in ("oeos_events_v1", "oeos_outbox_v1"):
            assert after[table][:-1] == before[table]
            assert len(after[table]) == len(before[table]) + 1
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == cancelled
        assert reopened.load("task-002").state is TaskStateV1.QUEUED
        assert reopened.events("task-001")[-1].payload_digest == _payload_digest(command)
        outbox = [row for row in reopened.pending_outbox() if row["task_id"] == "task-001"]
        assert [row["event_sequence"] for row in outbox] == [1, 2, 3]
        assert outbox[-1]["event_digest"] == event.event_digest


def test_historical_retry_after_outcome_uses_original_event_without_clock_or_save(tasks, monkeypatch):
    path, _, service, queue, _, queued = tasks
    command = _command(queued)
    service.cancel_queued("task-001", **command)
    current = service.record_outcome("task-001", "REVIEWED", fixtures.DIGEST_A)
    before = _snapshot(path)
    with SqliteTaskStore(path) as reopened:
        resumed, recovered_queue, runner = fixtures.service(reopened)
        assert resumed.recover_queued() == ("task-002",)
        assert recovered_queue.enqueue("task-001")
        monkeypatch.setattr(reopened, "save", _forbidden)
        monkeypatch.setattr(resumed, "_clock", _forbidden)
        assert resumed.cancel_queued("task-001", **command) == current
        assert resumed.cancel_queued("task-001", **command) == current
        assert recovered_queue.snapshot() == queue.snapshot() == ("task-002",)
        assert runner.calls == []
    assert _snapshot(path) == before


@pytest.mark.parametrize("field,value,code", [
    ("expected_version", 1, "TASK_VERSION_MISMATCH"),
    ("expected_version", 3, "TASK_VERSION_MISMATCH"),
    ("expected_envelope_digest", fixtures.DIGEST_A, "TASK_ENVELOPE_MISMATCH"),
])
def test_fresh_mismatch_has_no_effects(tasks, field, value, code):
    path, _, service, queue, runner, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), field: value})
    assert error.value.code == code
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before
    assert runner.calls == []


@pytest.mark.parametrize("field,value,code", [
    ("request_digest", fixtures.DIGEST_B, "TASK_VERSION_MISMATCH"),
    ("expected_version", 1, "TASK_VERSION_MISMATCH"),
    ("expected_version", 3, "TASK_NOT_QUEUED"),
    ("expected_envelope_digest", fixtures.DIGEST_A, "TASK_ENVELOPE_MISMATCH"),
])
def test_changed_historical_request_does_not_remove_lingering_queue_entry(tasks, field, value, code):
    path, _, service, queue, _, queued = tasks
    service.cancel_queued("task-001", **_command(queued))
    queue.enqueue("task-001")
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), field: value})
    assert error.value.code == code
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("state", [TaskStateV1.PREFLIGHT, TaskStateV1.REFUSED])
def test_nonqueued_task_refuses_even_with_current_version(tasks, state):
    path, store, service, queue, _, queued = tasks
    current = queued.transition(state, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A)
    store.save(current, expected_version=queued.version)
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **_command(current))
    assert error.value.code == "TASK_NOT_QUEUED"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("value", [True, False, 0, -1, 10**9, 2.0, "2", None])
def test_invalid_version_refuses_before_load_clock_or_queue(tasks, monkeypatch, value):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    monkeypatch.setattr(store, "load", _forbidden)
    monkeypatch.setattr(queue, "remove", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **{**_command(queued), "expected_version": value})
    assert error.value.code == "INVALID_EXPECTED_VERSION"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("field,value", [
    ("task_id", " task-001"), ("task_id", "task/001"), ("task_id", None),
    ("expected_envelope_digest", "a" * 64),
    ("expected_envelope_digest", "sha256:" + "A" * 64),
    ("request_digest", "sha256:" + "c" * 63), ("request_digest", False),
])
def test_invalid_identifier_or_digest_refuses_before_effects(tasks, monkeypatch, field, value):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    arguments = {"task_id": "task-001", **_command(queued), field: value}
    monkeypatch.setattr(store, "load", _forbidden)
    monkeypatch.setattr(queue, "remove", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    with pytest.raises(TaskInvariantError) as error:
        service.cancel_queued(**arguments)
    assert error.value.code == "INVALID_FIELD"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


def test_ordinary_cancel_is_not_a_guarded_retry(tasks):
    path, _, service, queue, _, queued = tasks
    service.cancel("task-001")
    queue.enqueue("task-001")
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued("task-001", **_command(queued))
    assert error.value.code == "TASK_VERSION_MISMATCH"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


@pytest.mark.parametrize("variant", ["event-type", "from-state", "same-state"])
def test_matching_payload_requires_the_exact_queued_cancellation_transition(tasks, variant):
    path, store, service, queue, _, queued = tasks
    current, event_type = queued, "TASK_CANCELLED"
    if variant == "from-state":
        current = TaskAggregateV1.submit(
            fixtures.envelope("task-003", "idem-003"), fixtures.capabilities(), service._clock()
        )
        store.create(current)
        queue.enqueue("task-003")
    elif variant == "event-type":
        event_type = "TASK_STATE_CHANGED"
    else:
        current = service.cancel("task-001")
        queue.enqueue("task-001")
    command = _command(current)
    arguments = {"occurred_at_utc": service._clock(), "payload_digest": _payload_digest(command)}
    if variant == "same-state":
        terminal = current.record(event_type, **arguments)
    else:
        terminal = current.transition(TaskStateV1.CANCELLED, event_type=event_type, **arguments)
    store.save(terminal, expected_version=current.version)
    before, queue_before = _snapshot(path), queue.snapshot()
    with pytest.raises(TaskServiceError) as error:
        service.cancel_queued(current.envelope.task_id, **command)
    assert error.value.code == "TASK_VERSION_MISMATCH"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before


def test_outbox_failure_rolls_back_task_event_and_queue_then_allows_retry(tasks):
    path, store, service, queue, _, queued = tasks
    before, queue_before = _snapshot(path), queue.snapshot()
    store._conn.execute("""
        CREATE TRIGGER cancel_outbox_abort BEFORE INSERT ON oeos_outbox_v1
        WHEN NEW.task_id = 'task-001' AND NEW.event_sequence = 3
        BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END
    """)
    with pytest.raises(TaskStoreError) as error:
        service.cancel_queued("task-001", **_command(queued))
    assert error.value.code == "TASK_SAVE_FAILED"
    assert _snapshot(path) == before
    assert queue.snapshot() == queue_before
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == queued
    store._conn.execute("DROP TRIGGER cancel_outbox_abort")
    assert service.cancel_queued("task-001", **_command(queued)).state is TaskStateV1.CANCELLED
    assert queue.snapshot() == ("task-002",)


def test_concurrent_startup_wins_and_cancellation_preserves_queue(tasks, monkeypatch):
    path, store, service, queue, runner, queued = tasks
    original_save = store.save
    winner_snapshot = []
    with SqliteTaskStore(path) as competing:
        stale = competing.load("task-001")
        started = stale.transition(
            TaskStateV1.PREFLIGHT, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A
        )

        def save_after_startup(task, *, expected_version):
            competing.save(started, expected_version=stale.version)
            winner_snapshot.append(_snapshot(path))
            original_save(task, expected_version=expected_version)

        monkeypatch.setattr(store, "save", save_after_startup)
        with pytest.raises(TaskStoreError) as error:
            service.cancel_queued("task-001", **_command(queued))
        assert error.value.code == "CONCURRENCY_CONFLICT"
    assert _snapshot(path) == winner_snapshot[0]
    assert queue.snapshot() == ("task-001", "task-002")
    assert runner.calls == []
    with SqliteTaskStore(path) as reopened:
        assert reopened.load("task-001") == started


def test_cancellation_wins_and_stale_startup_cannot_overwrite_it(tasks):
    path, _, service, queue, _, queued = tasks
    with SqliteTaskStore(path) as competing:
        stale = competing.load("task-001")
        cancelled = service.cancel_queued("task-001", **_command(queued))
        before = _snapshot(path)
        started = stale.transition(
            TaskStateV1.PREFLIGHT, occurred_at_utc=service._clock(), payload_digest=fixtures.DIGEST_A
        )
        with pytest.raises(TaskStoreError) as error:
            competing.save(started, expected_version=stale.version)
        assert error.value.code == "CONCURRENCY_CONFLICT"
        assert competing.load("task-001") == cancelled
    assert _snapshot(path) == before
    assert queue.snapshot() == ("task-002",)


def test_committed_cancellation_recovers_crash_before_queue_removal(tasks, monkeypatch):
    path, store, service, queue, _, queued = tasks
    original_remove = queue.remove

    def crash_after_commit(task_id):
        with SqliteTaskStore(path) as reopened:
            assert reopened.load(task_id).state is TaskStateV1.CANCELLED
        raise RuntimeError("simulated process interruption after durable commit")

    monkeypatch.setattr(queue, "remove", crash_after_commit)
    with pytest.raises(RuntimeError, match="after durable commit"):
        service.cancel_queued("task-001", **_command(queued))
    assert queue.snapshot() == ("task-001", "task-002")
    before = _snapshot(path)
    monkeypatch.setattr(queue, "remove", original_remove)
    monkeypatch.setattr(store, "save", _forbidden)
    monkeypatch.setattr(service, "_clock", _forbidden)
    assert service.cancel_queued("task-001", **_command(queued)).state is TaskStateV1.CANCELLED
    assert queue.snapshot() == ("task-002",)
    assert _snapshot(path) == before
