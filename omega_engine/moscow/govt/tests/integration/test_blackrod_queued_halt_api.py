"""Operator HTTP transport around real queued-halt SQLite workflows."""

import asyncio
import json
import sqlite3
from contextlib import closing

import pytest
from fastapi.testclient import TestClient

from omega_engine_governance.frontend.api.main import app
from omega_engine_governance.frontend.api.queued_halts import QueuedHaltApiConfig
from omega_engine_governance.infrastructure.blackrod_enforcement.configured_queued_halt_authorizer import (
    ConfiguredQueuedHaltAuthorizer,
)
from omega_engine_governance.infrastructure.blackrod_enforcement.sqlite_queued_halt_incident_store import (
    SqliteQueuedHaltIncidentStore,
)
from omega_engine_governance.infrastructure.storage.schema_totality import SchemaContractError
from omega_engine_governance.tests.integration import test_blackrod_queued_halt as integration
from omega_engine_operating_system.application import TaskStoreError
from omega_engine_operating_system.domain import TaskStateV1
from omega_engine_operating_system.infrastructure import SqliteTaskStore

host = integration.host
BASE = "/api/blackrod/queued-halts"
TOKEN = "http-test-operator-credential-0123456789"
HEADERS = {"Authorization": f"Bearer {TOKEN}"}


def _secure(headers):
    assert headers["cache-control"] == "no-store"
    assert headers["pragma"] == "no-cache"
    assert headers["x-content-type-options"] == "nosniff"


def _error(response, status, code):
    assert response.status_code == status, response.text
    assert response.json() == {"detail": {"code": code}}
    _secure(response.headers)


def _forbidden(*args, **kwargs):
    pytest.fail("transport refusal or retained GET crossed the protected boundary")


@pytest.fixture
def client(host, monkeypatch):
    config = QueuedHaltApiConfig(TOKEN, integration._workflow(host))
    monkeypatch.setattr(app.state, "queued_halt_config", config, raising=False)
    return TestClient(app)


def _asgi(headers, chunks=None, *, path=BASE, method="POST", query=b""):
    """Exercise the real app while observing how many body chunks it receives."""
    sent, consumed = [], []
    remaining = iter(chunks or ())

    async def receive():
        try:
            body, more = next(remaining)
        except StopIteration:
            pytest.fail("the route read a forbidden or unnecessary body chunk")
        consumed.append(len(body))
        return {"type": "http.request", "body": body, "more_body": more}

    async def send(message):
        sent.append(message)

    scope = {"type": "http", "asgi": {"version": "3.0"}, "http_version": "1.1",
             "method": method, "scheme": "http", "path": path, "raw_path": path.encode(),
             "query_string": query, "root_path": "", "headers": headers,
             "server": ("testserver", 80), "client": ("testclient", 123)}
    asyncio.run(app(scope, receive, send))
    start = next(message for message in sent if message["type"] == "http.response.start")
    body = b"".join(message.get("body", b"") for message in sent if message["type"] == "http.response.body")
    response_headers = {key.decode(): value.decode() for key, value in start["headers"]}
    _secure(response_headers)
    return start["status"], json.loads(body), consumed


def test_queued_halt_route_is_mounted_but_unconfigured_by_default(monkeypatch):
    monkeypatch.delattr(app.state, "queued_halt_config", raising=False)
    response = TestClient(app).post("/api/blackrod/queued-halts", json={})
    _error(response, 503, "QUEUED_HALT_API_UNCONFIGURED")


@pytest.mark.parametrize("content_type", ["application/json", "application/json; charset=utf-8"])
def test_signed_post_get_and_restart_retry_retain_real_effect(host, client, monkeypatch, content_type):
    other_before = integration._task_snapshot(host.task_path, "task-002")
    response = client.post(BASE, headers={**HEADERS, "Content-Type": content_type},
                           content=integration._canonical(host.request.to_payload()))
    assert response.status_code == 200, response.text
    _secure(response.headers)
    incident = response.json()
    assert incident["status"] == "OBSERVED_APPLIED"
    assert incident["authority_effect"] == "None"
    assert incident["request"] == host.request.to_payload()
    assert incident["after"]["state"] == "CANCELLED"
    with SqliteTaskStore(host.task_path) as reopened:
        assert reopened.load("task-001").state is TaskStateV1.CANCELLED
        assert reopened.load("task-001").version == 3
    assert integration._task_snapshot(host.task_path, "task-002") == other_before
    assert host.queue.snapshot() == ("task-002",)
    assert host.runner.calls == []
    task_before = integration._task_snapshot(host.task_path)
    gov_before = integration._governance_snapshot(host.governance_path)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    monkeypatch.setattr(host.readback, "read", _forbidden)
    restarted = integration._workflow(host,
        incident_store=SqliteQueuedHaltIncidentStore(host.governance_path),
        authorizer=ConfiguredQueuedHaltAuthorizer((), clock=lambda: integration.NOW))
    monkeypatch.setattr(app.state, "queued_halt_config", QueuedHaltApiConfig(TOKEN, restarted))
    read = client.get(f"{BASE}/{host.request.request_id}", headers=HEADERS)
    assert read.status_code == 200 and read.json() == incident
    _secure(read.headers)
    replay = client.post(BASE, headers=HEADERS, json=host.request.to_payload())
    assert replay.status_code == 200 and replay.json() == incident
    _secure(replay.headers)
    assert integration._task_snapshot(host.task_path) == task_before
    assert integration._governance_snapshot(host.governance_path) == gov_before


@pytest.mark.parametrize("authorization,status,code", [
    ([], 401, "OPERATOR_CREDENTIAL_REQUIRED"),
    ([(b"authorization", b"Bearer wrong-secret")], 403, "OPERATOR_CREDENTIAL_REFUSED"),
    ([(b"authorization", b"Basic secret")], 401, "OPERATOR_CREDENTIAL_REQUIRED"),
    ([(b"authorization", f"Bearer {TOKEN}".encode())] * 2, 401, "OPERATOR_CREDENTIAL_REQUIRED"),
])
def test_operator_authentication_precedes_body_authority_and_storage(host, client, monkeypatch, authorization, status, code):
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    monkeypatch.setattr(host.authorizer, "verify", _forbidden)
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    observed, payload, consumed = _asgi(authorization + [(b"content-type", b"application/json")])
    assert (observed, payload) == (status, {"detail": {"code": code}})
    assert consumed == []


@pytest.mark.parametrize("variant,code", [
    ("bad-signature", "QUEUED_HALT_AUTHENTICATION_FAILED"),
    ("expired", "QUEUED_HALT_EXPIRED"),
    ("revoked", "QUEUED_HALT_DELEGATION_REFUSED"),
])
def test_operator_token_does_not_replace_signed_authority(host, client, variant, code):
    payload = host.request.to_payload()
    if variant == "bad-signature":
        payload["signature"] = "0" * 64
    elif variant == "expired":
        payload = integration._signed_request_payload(host.mandate, expires_at="2026-10-11T11:59:59.000000Z")
    else:
        host.authorizer.revoke(host.mandate.delegation_id)
    task_before, gov_before = integration._task_snapshot(host.task_path), integration._governance_snapshot(host.governance_path)
    _error(client.post(BASE, headers=HEADERS, json=payload), 403, code)
    assert integration._task_snapshot(host.task_path) == task_before
    assert integration._governance_snapshot(host.governance_path) == gov_before


@pytest.mark.parametrize("variant", [
    "duplicate", "unknown", "missing", "bool-version", "float-version", "string-version",
    "null", "array", "syntax", "nan", "infinity", "negative-infinity", "invalid-utf8",
])
def test_malformed_json_and_coercive_fields_refuse_before_workflow(host, client, monkeypatch, variant):
    payload = host.request.to_payload()
    changes = {"unknown": {"private-extra": "secret"}, "bool-version": {"expected_version": True},
               "float-version": {"expected_version": 2.0}, "string-version": {"expected_version": "2"},
               "nan": {"expected_version": float("nan")}, "infinity": {"expected_version": float("inf")},
               "negative-infinity": {"expected_version": float("-inf")}}
    payload.update(changes.get(variant, {}))
    if variant == "missing":
        del payload["signature"]
    raw = json.dumps(payload).encode()
    raw = {"null": b"null", "array": b"[]", "syntax": b"{private-secret", "invalid-utf8": b"\xff"}.get(variant, raw)
    if variant == "duplicate":
        raw = raw[:-1] + b',"request_id":"private-second-key"}'
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    _error(client.post(BASE, headers={**HEADERS, "Content-Type": "application/json"}, content=raw),
           422, "INVALID_QUEUED_HALT_REQUEST")


@pytest.mark.parametrize("media,encoding", [
    ("text/plain", "identity"), (None, "identity"), ("application/json", "gzip"),
    ("application/json; charset=iso-8859-1", "identity"),
    ("application/json; charset=utf-8; charset=utf-8", "identity"),
    ("application/json; private=secret", "identity"),
])
def test_unsupported_media_or_encoding_is_refused_without_reading_body(host, client, monkeypatch, media, encoding):
    headers = [(b"authorization", f"Bearer {TOKEN}".encode()), (b"content-encoding", encoding.encode())]
    if media is not None:
        headers.append((b"content-type", media.encode()))
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    status, payload, consumed = _asgi(headers)
    assert (status, payload) == (415, {"detail": {"code": "UNSUPPORTED_QUEUED_HALT_MEDIA"}})
    assert consumed == []


@pytest.mark.parametrize("duplicates", [
    [(b"content-type", b"application/json"), (b"content-type", b"application/json")],
    [(b"content-type", b"application/json"), (b"content-encoding", b"identity"), (b"content-encoding", b"gzip")],
    [(b"content-type", b"application/json"), (b"content-encoding", b"identity"), (b"content-encoding", b"identity")],
])
def test_duplicate_media_headers_are_refused_before_body_or_storage(host, client, monkeypatch, duplicates):
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    status, payload, consumed = _asgi([(b"authorization", f"Bearer {TOKEN}".encode()), *duplicates])
    assert (status, payload) == (415, {"detail": {"code": "UNSUPPORTED_QUEUED_HALT_MEDIA"}})
    assert consumed == []


def test_streaming_body_cap_stops_before_additional_chunk_or_storage(host, client, monkeypatch):
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    headers = [(b"authorization", f"Bearer {TOKEN}".encode()), (b"content-type", b"application/json")]
    status, payload, consumed = _asgi(headers, [(b" " * 16384, True), (b" ", True)])
    assert (status, payload) == (413, {"detail": {"code": "QUEUED_HALT_REQUEST_TOO_LARGE"}})
    assert consumed == [16384, 1]


def test_exact_body_limit_can_execute_real_signed_request(host, client):
    raw = integration._canonical(host.request.to_payload())
    raw += b" " * (16384 - len(raw))
    response = client.post(BASE, headers={**HEADERS, "Content-Type": "application/json"}, content=raw)
    assert response.status_code == 200 and response.json()["status"] == "OBSERVED_APPLIED"
    _secure(response.headers)
    with SqliteTaskStore(host.task_path) as reopened:
        assert reopened.load("task-001").state is TaskStateV1.CANCELLED


@pytest.mark.parametrize("method", ["GET", "POST"])
def test_queries_are_rejected_before_body_or_store(host, client, monkeypatch, method):
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    path = BASE if method == "POST" else f"{BASE}/{host.request.request_id}"
    status, payload, consumed = _asgi(
        [(b"authorization", f"Bearer {TOKEN}".encode())], path=path, method=method,
        query=b"private-key=private-secret")
    assert (status, payload) == (422, {"detail": {"code": "INVALID_QUEUED_HALT_REQUEST"}})
    assert consumed == []


@pytest.mark.parametrize("status", ["REQUESTED", "UNKNOWN"])
def test_get_only_returns_retained_observation_without_reconcile(host, client, monkeypatch, status):
    if status == "REQUESTED":
        before = host.readback.read("task-001", expected_version=2)
        incident, created = host.incidents.reserve(host.request, host.mandate, before)
        assert created is True
        retained = incident.to_payload()
    else:
        monkeypatch.setattr(host.control, "cancel", lambda request: None)
        created = client.post(BASE, headers=HEADERS, json=host.request.to_payload())
        assert created.status_code == 200 and created.json()["status"] == "UNKNOWN"
        retained = created.json()
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    monkeypatch.setattr(host.readback, "read", _forbidden)
    monkeypatch.setattr(host.authorizer, "verify", _forbidden)
    monkeypatch.setattr(app.state.queued_halt_config.workflow, "execute", _forbidden)
    before = integration._governance_snapshot(host.governance_path)
    response = client.get(f"{BASE}/{host.request.request_id}", headers=HEADERS)
    assert response.status_code == 200 and response.json() == retained
    _secure(response.headers)
    assert integration._governance_snapshot(host.governance_path) == before


def test_post_can_return_recorded_refusal_without_claiming_effect(host, client, monkeypatch):
    original_reserve = host.incidents.reserve

    def revoked_after_intent(request, mandate, before):
        value = original_reserve(request, mandate, before)
        host.authorizer.revoke(mandate.delegation_id)
        return value

    monkeypatch.setattr(host.incidents, "reserve", revoked_after_intent)
    before = integration._task_snapshot(host.task_path)
    response = client.post(BASE, headers=HEADERS, json=host.request.to_payload())
    assert response.status_code == 200 and response.json()["status"] == "REFUSED"
    _secure(response.headers)
    assert integration._task_snapshot(host.task_path) == before


@pytest.mark.parametrize("request_id", [".invalid", "with space", "é", "x" * 129])
def test_get_id_grammar_refuses_before_storage(host, client, monkeypatch, request_id):
    monkeypatch.setattr(host.incidents, "get", _forbidden)
    _error(client.get(f"{BASE}/{request_id}", headers=HEADERS), 422, "INVALID_QUEUED_HALT_REQUEST_ID")


def test_missing_retained_request_is_404(client):
    _error(client.get(f"{BASE}/missing-request", headers=HEADERS), 404, "QUEUED_HALT_INCIDENT_NOT_FOUND")


def test_changed_replay_is_conflict_without_second_effect(host, client):
    assert client.post(BASE, headers=HEADERS, json=host.request.to_payload()).status_code == 200
    changed = integration._signed_request_payload(host.mandate, evidence_digest=integration.tasks.DIGEST_A)
    before = integration._task_snapshot(host.task_path)
    _error(client.post(BASE, headers=HEADERS, json=changed), 409, "QUEUED_HALT_REQUEST_CONFLICT")
    assert integration._task_snapshot(host.task_path) == before


@pytest.mark.parametrize("exception", [OSError("private database path"), sqlite3.OperationalError("private SQL"),
                                       TaskStoreError("private-code", "private storage detail"),
                                       SchemaContractError("private schema detail")])
def test_storage_errors_are_sanitized_and_uncacheable(host, client, monkeypatch, exception):
    def unavailable(request_id):
        raise exception

    monkeypatch.setattr(host.incidents, "get", unavailable)
    _error(client.get(f"{BASE}/request-1", headers=HEADERS), 503, "QUEUED_HALT_STORAGE_UNAVAILABLE")
    _error(client.post(BASE, headers=HEADERS, json=host.request.to_payload()), 503, "QUEUED_HALT_STORAGE_UNAVAILABLE")


def test_stored_corruption_is_sanitized_for_read_and_replay(host, client, monkeypatch):
    assert client.post(BASE, headers=HEADERS, json=host.request.to_payload()).status_code == 200
    with closing(sqlite3.connect(host.governance_path)) as connection:
        connection.execute("DROP TRIGGER queued_halt_incidents_preserve_intent")
        connection.execute("UPDATE queued_halt_incidents SET request_json = 'private-corrupt-json'")
        connection.commit()
    monkeypatch.setattr(host.control, "cancel", _forbidden)
    _error(client.get(f"{BASE}/{host.request.request_id}", headers=HEADERS), 500, "INVALID_STORED_QUEUED_HALT_INCIDENT")
    _error(client.post(BASE, headers=HEADERS, json=host.request.to_payload()), 500, "INVALID_STORED_QUEUED_HALT_INCIDENT")


@pytest.mark.parametrize("token", ["", "x" * 31, "x" * 257, "é" * 32, "x" * 31 + " "])
def test_config_rejects_invalid_operator_credentials(host, token):
    with pytest.raises(ValueError):
        QueuedHaltApiConfig(token, integration._workflow(host))


def test_config_requires_real_workflow_and_redacts_token(host):
    with pytest.raises(ValueError):
        QueuedHaltApiConfig(TOKEN, object())
    config = QueuedHaltApiConfig(TOKEN, integration._workflow(host))
    assert TOKEN not in repr(config)
