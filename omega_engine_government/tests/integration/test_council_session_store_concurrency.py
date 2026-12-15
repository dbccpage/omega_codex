"""Detached session compare-and-swap controls. AuthorityEffect: None."""

import sqlite3
from concurrent.futures import ThreadPoolExecutor
from contextlib import closing, nullcontext
from copy import deepcopy
from threading import Barrier, Lock

import pytest

from omega_engine_governance.domain.council_deliberation.deliberation_session import (
    DeliberationSession,
)
from omega_engine_governance.domain.shared_kernel.events.domain_event import DomainEvent
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.shared_kernel.value_objects.sequence_number import (
    SequenceNumber,
)
from omega_engine_governance.domain.shared_kernel.value_objects.temporal import TimestampUtc
from omega_engine_governance.infrastructure.council_deliberation.in_memory_session_store import (
    InMemorySessionStore,
)
from omega_engine_governance.infrastructure.council_deliberation.sqlite_session_store import (
    SqliteSessionStore,
)
from omega_engine_governance.infrastructure.storage.sqlite_governance_unit_of_work import (
    SqliteGovernanceUnitOfWork,
)
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_governance.use_cases.council_deliberation.workflows.council_deliberation_workflow import (
    CouncilDeliberationWorkflow,
)

configured = http.configured


def _new(sid="new-session"):
    return DeliberationSession(id=Identifier(sid), council_name="LogosTechne", topic="Original",
                               version=SequenceNumber(7))


def _event(session):
    event = DomainEvent(Identifier("storage-probe-event"), session.id, "StorageRevisionProbe",
                        TimestampUtc(http.NOW), session.version.next(), http.digest("event payload"))
    session.record_event(event)
    return event


@pytest.fixture(params=["sqlite", "memory"])
def repository(request, tmp_path):
    if request.param == "memory":
        yield InMemorySessionStore(), nullcontext()
        return
    uow = SqliteGovernanceUnitOfWork(str(tmp_path / "store.sqlite"))
    try:
        yield SqliteSessionStore(uow), uow
    finally:
        uow.close()


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _load(config):
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        return SqliteSessionStore(uow).get(http.SID)
    finally:
        uow.close()


def test_stale_detached_save_cannot_overwrite_public_terminal_session(configured, monkeypatch):
    client, config, grants = configured
    detached = _load(config)
    old_revision = detached.storage_revision
    pending = _event(detached)
    context = http.read(client)["context_digest"]
    commands = [
        ("votes", {"ballots": [http.ballot(grant) for grant in grants[:2]]}),
        ("observations", {"context_digest": context, "kind": "woland_interjection", "text": "Recorded"}),
        ("attendance", {"context_digest": context, "request_id": "present", "target_type": "SEAT",
                        "target_id": "A", "presence": "PRESENT"}),
        ("decision", {"motion_text": http.MOTION, "request_id": "close"}),
    ]
    for route, body in commands:
        response = client.post(http.BASE + "/" + route, headers=http.HEADERS, json=body)
        assert response.status_code == 200, response.text
    terminal = http.read(client)
    assert terminal["status"] == "RESOLVED"
    assert terminal["storage_revision"] == old_revision + len(commands)
    before = _snapshot(config)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    registered, conflict = [], None
    try:
        register = uow.register_aggregate

        def observe_registration(session):
            registered.append(session)
            register(session)

        monkeypatch.setattr(uow, "register_aggregate", observe_registration)
        try:
            with uow:
                SqliteSessionStore(uow).save(detached)
        except DomainInvariantError as error:
            conflict = error.code
    finally:
        uow.close()
    assert http.read(client) == terminal
    assert _snapshot(config) == before
    assert conflict == "SESSION_REVISION_CONFLICT" and registered == []
    assert detached.storage_revision == old_revision
    assert detached.uncommitted_events() == (pending,)
    assert detached.version == pending.version


def test_save_returns_revision_without_mutating_input_or_event_version(repository):
    store, uow = repository
    session = _new()
    assert session.storage_revision == 0
    with uow:
        assert store.save(session) == 1
        assert session.storage_revision == 0
    stored = store.get(session.id.value)
    assert stored.storage_revision == 1 and stored.version.value == 7
    session.topic = "Unpublished caller edit"
    assert store.get(session.id.value).topic == "Original"
    stored.topic = "Committed edit"
    with uow:
        assert store.save(stored) == 2
    assert stored.storage_revision == 1 and stored.version.value == 7
    assert store.get(session.id.value).storage_revision == 2
    assert store.get(session.id.value).topic == "Committed edit"


@pytest.mark.parametrize("kind", ["insert-collision", "missing-positive"])
def test_insert_collision_and_missing_positive_revision_refuse(repository, kind):
    store, uow = repository
    session = _new()
    with uow:
        store.save(session)
    probe = deepcopy(session)
    if kind == "missing-positive":
        probe.id, probe.storage_revision = Identifier("missing"), 1
    with pytest.raises(DomainInvariantError) as error, uow:
        store.save(probe)
    assert error.value.code == "SESSION_REVISION_CONFLICT"
    assert store.get(session.id.value).storage_revision == 1
    assert store.get("missing") is None
    assert probe.storage_revision == (1 if kind == "missing-positive" else 0)


@pytest.mark.parametrize("revision", [True, -1, 1.5, "1", 2 ** 63])
def test_invalid_revision_never_creates_a_row(repository, revision):
    store, uow = repository
    session = _new()
    session.storage_revision = revision
    with pytest.raises(DomainInvariantError) as error, uow:
        store.save(session)
    assert error.value.code == "INVALID_SESSION_REVISION"
    assert store.get(session.id.value) is None


def test_revision_exhaustion_refuses_without_wrapping(repository):
    store, uow = repository
    session = _new()
    session.storage_revision = 2 ** 63 - 1
    with pytest.raises(DomainInvariantError) as error, uow:
        store.save(session)
    assert error.value.code == "SESSION_REVISION_EXHAUSTED"
    assert session.storage_revision == 2 ** 63 - 1
    assert store.get(session.id.value) is None


def test_post_write_failure_rolls_back_revision_and_retains_input_events(configured):
    _, config, _ = configured
    session = _load(config)
    pending = _event(session)
    old_revision, before = session.storage_revision, _snapshot(config)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        with pytest.raises(RuntimeError, match="after write"), uow:
            assert store.save(session) == old_revision + 1
            raise RuntimeError("after write")
        assert _snapshot(config) == before
        assert session.storage_revision == old_revision and session.uncommitted_events() == (pending,)
        with uow:
            assert store.save(session) == old_revision + 1
        assert session.storage_revision == old_revision and session.uncommitted_events() == ()
        stored = store.get(http.SID)
        assert stored.storage_revision == old_revision + 1 and stored.version == pending.version
    finally:
        uow.close()


def test_failed_commit_does_not_publish_events_on_empty_uow_reuse(configured):
    _, config, _ = configured
    session = _load(config)
    pending = _event(session)
    old_revision, before = session.storage_revision, _snapshot(config)
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        uow.connection.execute("CREATE TRIGGER fail_outbox BEFORE INSERT ON governance_outbox "
                               "BEGIN SELECT RAISE(ABORT, 'injected outbox failure'); END")
        uow.connection.commit()
        with pytest.raises(sqlite3.IntegrityError, match="injected outbox failure"), uow:
            assert store.save(session) == old_revision + 1
        assert _snapshot(config) == before
        assert session.storage_revision == old_revision and session.uncommitted_events() == (pending,)
        uow.connection.execute("DROP TRIGGER fail_outbox")
        uow.connection.commit()
        with uow:
            pass
        assert _snapshot(config) == before
        assert session.uncommitted_events() == (pending,)
        with uow:
            assert store.save(session) == old_revision + 1
        after = _snapshot(config)
        assert len(after["governance_events"]) == len(after["governance_outbox"]) == 1
        assert after["governance_events"][0]["version"] == pending.version.value
        assert session.storage_revision == old_revision and session.uncommitted_events() == ()
    finally:
        uow.close()


def test_workflow_publishes_returned_revision_only_after_commit(configured, monkeypatch):
    _, config, _ = configured
    uow = SqliteGovernanceUnitOfWork(str(config.database_path))
    try:
        store = SqliteSessionStore(uow)
        loaded = store.get(http.SID)
        saved, commit = [], uow.commit
        save = store.save

        def capture(session):
            saved.append(session)
            return save(session)

        def inspect_commit():
            assert saved[0].storage_revision == loaded.storage_revision
            commit()
            assert saved[0].storage_revision == loaded.storage_revision

        monkeypatch.setattr(store, "save", capture)
        monkeypatch.setattr(uow, "commit", inspect_commit)
        result = CouncilDeliberationWorkflow(store, uow).record_observation(
            http.SID, loaded.decision.context.digest, "woland_interjection", "Stored once",
        )
        assert result.storage_revision == loaded.storage_revision + 1
        assert store.get(http.SID).storage_revision == result.storage_revision
        assert loaded.storage_revision == 1 and loaded.version == result.version
    finally:
        uow.close()


@pytest.mark.parametrize("route", ["observations", "attendance", "decision", "rejection"])
def test_exact_key_replay_does_not_consume_revision(configured, route):
    client, config, grants = configured
    context = http.read(client)["context_digest"]
    bodies = {
        "observations": {"context_digest": context, "kind": "woland_interjection", "text": "Once"},
        "attendance": {"context_digest": context, "target_type": "SEAT", "target_id": "A", "presence": "PRESENT"},
        "decision": {"motion_text": http.MOTION},
        "rejection": {"motion_text": http.MOTION, "context_digest": context},
    }
    if route in ("decision", "rejection"):
        choice = "NAY" if route == "rejection" else "AYE"
        response = client.post(http.BASE + "/votes", headers=http.HEADERS,
                               json={"ballots": [http.ballot(grant, choice) for grant in grants[:2]]})
        assert response.status_code == 200, response.text
    body = {**bodies[route], "request_id": "once"}
    first = client.post(http.BASE + "/" + route, headers=http.HEADERS, json=body)
    assert first.status_code == 200, first.text
    before = _snapshot(config)
    replay = http.client_for(config).post(http.BASE + "/" + route, headers=http.HEADERS, json=body)
    assert replay.status_code == 200 and replay.json() == first.json()
    assert _snapshot(config) == before


@pytest.mark.parametrize("value", [0, -1, "invalid"])
def test_invalid_stored_revision_is_typed_and_read_only(configured, value):
    client, config, _ = configured
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute("UPDATE council_sessions SET storage_revision=? WHERE session_id=?", (value, http.SID))
        connection.commit()
    before = _snapshot(config)
    response = client.get(http.BASE + "/decision", headers=http.HEADERS)
    assert response.status_code == 500, response.text
    assert response.json() == {"detail": {"code": "INVALID_STORED_SESSION_REVISION"}}
    assert _snapshot(config) == before


def test_legacy_migration_starts_at_one_without_rewriting_event_version(configured):
    client, config, _ = configured
    with closing(sqlite3.connect(config.database_path)) as connection:
        # Reconstruct the old table without modern triggers that refer to the new column.
        connection.execute("DROP TRIGGER nf_totality_council_sessions_insert")
        connection.execute("DROP TRIGGER nf_totality_council_sessions_update")
        connection.execute("ALTER TABLE council_sessions DROP COLUMN storage_revision")
        connection.commit()
    before = _snapshot(config)
    assert http.read(client)["storage_revision"] == 1
    after = _snapshot(config)
    for row in after["council_sessions"]:
        assert row.pop("storage_revision") == 1
    assert after == before


@pytest.mark.parametrize("backend", ["sqlite", "memory"])
def test_two_detached_writers_at_same_revision_have_one_winner(configured, backend):
    _, config, _ = configured
    memory, ready, initialize = InMemorySessionStore(), Barrier(2), Lock()
    if backend == "memory":
        memory.save(_new(http.SID))

    def write(index):
        uow = SqliteGovernanceUnitOfWork(str(config.database_path)) if backend == "sqlite" else None
        try:
            if uow is not None:
                with initialize:
                    uow.connection
            store = SqliteSessionStore(uow) if uow is not None else memory
            detached = store.get(http.SID)
            detached.topic = f"writer-{index}"
            ready.wait(timeout=10)
            try:
                with uow if uow is not None else nullcontext():
                    assert store.save(detached) == 2
                assert detached.storage_revision == 1
                return detached.topic
            except DomainInvariantError as error:
                assert error.code == "SESSION_REVISION_CONFLICT"
                return None
        finally:
            if uow is not None:
                uow.close()

    with ThreadPoolExecutor(max_workers=2) as pool:
        results = list(pool.map(write, (0, 1)))
    assert results.count(None) == 1
    winner = next(result for result in results if result is not None)
    stored = _load(config) if backend == "sqlite" else memory.get(http.SID)
    assert stored.topic == winner and stored.storage_revision == 2
