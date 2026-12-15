"""Real persisted fixture execution and custody. AuthorityEffect: None."""

import base64
import hashlib
import json
import os
import sqlite3
from contextlib import closing
from dataclasses import replace
from pathlib import Path

import pytest

from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.frontend.api import council_decisions as api
from omega_engine_governance.infrastructure.council_deliberation.configured_vote_authenticator import (
    ConfiguredVoteAuthenticator,
)
from omega_engine_governance.tests.integration import test_configured_council_start as start
from omega_engine_governance.tests.integration import test_council_decision_http as http
from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
)

EVIDENCE = "  Supplied bounded evidence.\r\n" + "Retain this source; " * 100 + "TAIL café / cafe\u0301\n"
MOTION = "  Exact motion begins.\r\n" + "A bounded premise; " * 100 + "MOTION TAIL\n"
ARTIFACT_NAMES = ["receipt.json", "summary.json", "novella.md", "dda_actions.jsonl",
                  "ddc.jsonl", "open_obligations.jsonl"]


@pytest.fixture
def fixture_host(tmp_path, monkeypatch):
    from omega_engine_governance.infrastructure.council_deliberation.woland_fixture_runner import (
        NativeCouncilFixtureRunner,
        WolandFixtureConfig,
    )

    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))
    _, config, command, grant = start.start_host.__wrapped__(tmp_path)
    command = {**command, "motion_text": MOTION, "evidence_digest": http.digest(EVIDENCE).value}
    context = config.profiles[0].context_for("motion-1", 1, MOTION, http.digest(EVIDENCE))
    grant = replace(grant, context_digest=context.digest)
    output = tmp_path / "fixture-runs"
    output.mkdir()
    host = Path(os.environ["OMEGA_SYMBOL_GAME_HOST"]).resolve()
    runner = NativeCouncilFixtureRunner(WolandFixtureConfig(
        output, host, Digest.sha256(hashlib.sha256(host.read_bytes()).hexdigest()),
    ))
    config = replace(config, fixture_runner=runner, authenticator=ConfiguredVoteAuthenticator(
        (grant,), clock=lambda: http.NOW,
    ))
    return http.client_for(config), config, command, grant


def _post(client, command, suffix, body, *, query=False):
    path = start.PREFIX + ("" if query else "/" + command["session_id"]) + "/" + suffix
    return client.post(path, params={"session_id": command["session_id"]} if query else {},
                       headers=http.HEADERS, json=body)


def _prepared(host, *, dissent=True):
    client, _, command, grant = host
    created = start.create(client, command)
    assert created.status_code == 201, created.text
    if dissent:
        response = _post(client, command, "votes", {"ballots": [http.ballot(grant, "NAY")]})
        assert response.status_code == 200, response.text
        response = _post(client, command, "attendance", {
            "context_digest": grant.context_digest.value, "request_id": "reported-seat",
            "target_type": "SEAT", "target_id": "A", "presence": "PRESENT",
            "note": "Operator report, not proof of identity",
        })
        assert response.status_code == 200, response.text
        response = _post(client, command, "observations", {
            "context_digest": grant.context_digest.value, "request_id": "retained-dissent",
            "kind": "woland_interjection", "text": "Do not silently omit this dissent.",
        })
        assert response.status_code == 200, response.text
    return _read(client, command)


def _read(client, command):
    response = start.read(client, command)
    assert response.status_code == 200, response.text
    return response.json()


def _body(view, **changes):
    return {"context_digest": view["context_digest"],
            "expected_storage_revision": view["storage_revision"],
            "request_id": "fixture-first", "evidence_text": EVIDENCE, **changes}


def _snapshot(config):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.row_factory = sqlite3.Row
        return {table: [dict(row) for row in connection.execute(f"SELECT * FROM {table} ORDER BY rowid")]
                for table in ("council_sessions", "governance_events", "governance_outbox")}


def _sql(config, statement, parameters=()):
    with closing(sqlite3.connect(config.database_path)) as connection:
        connection.execute(statement, parameters)
        connection.commit()


def _hash(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True, separators=(",", ":"),
                                     ensure_ascii=True).encode()).hexdigest()


def _accepted(host, body):
    client, _, command, _ = host
    response = _post(client, command, "fixture-observations", body)
    assert response.status_code == 200, response.text
    return response.json()


def _expected_input(before, body, command, grant):
    observation_digest = _hash({
        "schema": "oegov-observation-request-v1", "session_id": command["session_id"],
        "context_digest": before["context_digest"], "kind": "woland_interjection",
        "text": "Do not silently omit this dissent.", "detail": "",
    })
    return {
        "schema": "oegov-fixture-input-v2", "session_id": command["session_id"],
        "storage_revision": before["storage_revision"], "request_id": body["request_id"],
        "command_digest": _hash({"schema": "oegov-fixture-observation-command-v1",
                                  "session_id": command["session_id"], **body}),
        "status": before["status"], "topic": command["topic"], "context": before["context"],
        "context_digest": before["context_digest"], "motion_text": MOTION, "evidence_text": EVIDENCE,
        "ballots": [{"scheme": "oegov-ballot-hmac-sha256-v1", **http.ballot(grant, "NAY")}],
        "observations": {
            "records": before["observations"], "requests": {"retained-dissent": observation_digest},
            "entries": before["observation_history"]["entries"],
            "legacy_counts": {name: 0 for name in before["observations"]}, "legacy_request_ids": [],
        },
        "attendance": {"guest_vocabulary": "standing-invitations-v1", "provenance": "OPERATOR_REPORTED",
                       "identity_verification": "UNVERIFIED", "entries": before["attendance"]["entries"]},
        "statements": before["statements"],
        "prior_fixtures": [], "authority_effect": "None",
    }


def test_public_fixture_execution_retains_exact_inputs_and_artifacts(fixture_host):
    client, config, command, grant = fixture_host
    before = _prepared(fixture_host)
    body = _body(before)
    after = _accepted(fixture_host, body)
    assert after["storage_revision"] == before["storage_revision"] + 1
    assert {k: v for k, v in after.items() if k not in ("storage_revision", "fixture_observations")} == {
        k: v for k, v in before.items() if k not in ("storage_revision", "fixture_observations")}
    record, = after["fixture_observations"]
    assert record["sequence"] == 1 and record["command"] == body
    assert record["command_digest"] == _hash({"schema": "oegov-fixture-observation-command-v1",
                                               "session_id": command["session_id"], **body})
    assert record["input_digest"] == hashlib.sha256(record["input_json"].encode()).hexdigest()
    assert record["input_json"] == json.dumps(_expected_input(before, body, command, grant),
                                              sort_keys=True, separators=(",", ":"), ensure_ascii=True)
    result = record["result"]
    artifacts = result["artifacts"]
    assert [item["name"] for item in artifacts] == ARTIFACT_NAMES
    raw = {item["name"]: base64.b64decode(item["content_b64"], validate=True) for item in artifacts}
    for item in artifacts:
        assert hashlib.sha256(raw[item["name"]]).hexdigest() == item["sha256"]
    summary = json.loads(raw["summary.json"])
    assert summary["carrier_final"]["input_context"] == json.loads(record["input_json"])
    assert summary["carrier_final"]["input_context_provenance"]["derived_conclusions"] is False
    assert summary["motion_votes_cast"] == 0 and summary["authority_effect"] == "None"
    assert result["native_binary_sha256"] == hashlib.sha256(
        Path(os.environ["OMEGA_SYMBOL_GAME_HOST"]).read_bytes()).hexdigest()
    result_hashes = {key: result[key] for key in (
        "task_key", "receipt_id", "native_binary_sha256", "status", "disposition", "routing_terminal")}
    result_hashes.update(raw_result_sha256=hashlib.sha256(result["raw_result_json"].encode()).hexdigest(),
                         artifacts=[{"name": item["name"], "sha256": item["sha256"]} for item in artifacts])
    assert record["record_digest"] == _hash({
        "schema": "oegov-fixture-observation-record-v1", "sequence": 1,
        "command": body, "command_digest": record["command_digest"],
        "input_digest": record["input_digest"], "result": result_hashes,
    })
    assert _read(http.client_for(replace(config, fixture_runner=None)), command) == after
    later = _accepted(fixture_host, _body(after, request_id="fixture-second"))
    assert later["fixture_observations"][0] == record
    second = later["fixture_observations"][1]
    assert second["sequence"] == 2
    assert json.loads(second["input_json"])["prior_fixtures"] == [{
        "receipt_id": result["receipt_id"], "input_digest": record["input_digest"],
        "record_digest": record["record_digest"], "novella": raw["novella.md"].decode("utf-8"),
    }]


def test_exact_replay_after_terminal_and_runner_removal_has_no_effect(fixture_host):
    client, config, command, _ = fixture_host
    before = _prepared(fixture_host)
    body = _body(before)
    _accepted(fixture_host, body)
    for summary_path in config.fixture_runner.config.output_root.rglob("summary.json"):
        summary_path.unlink()  # Owned attempt output; historical reads must use retained SQLite bytes.
    closed = _post(client, command, "rejection", {
        "context_digest": before["context_digest"], "motion_text": MOTION, "request_id": "close",
    })
    assert closed.status_code == 200, closed.text
    offline = http.client_for(replace(config, fixture_runner=None, authenticator=ConfiguredVoteAuthenticator(
        (), clock=lambda: http.NOW,
    )))
    snapshot = _snapshot(config)
    response = _post(offline, command, "fixture-observations", body, query=True)
    assert response.status_code == 200, response.text
    assert response.json() == closed.json()
    for change, code in (({"evidence_text": EVIDENCE + "!"}, "FIXTURE_REQUEST_CONFLICT"),
                         ({"request_id": "fresh"}, "SESSION_CLOSED")):
        refused = _post(offline, command, "fixture-observations", {**body, **change})
        assert refused.status_code == 409, refused.text
        assert refused.json()["detail"]["code"] == code
    assert _snapshot(config) == snapshot


class _ForbiddenRunner:
    def run(self, captured):
        pytest.fail("Refused request invoked the fixture runner")


@pytest.mark.parametrize("changes,status,code", [
    ({"context_digest": "f" * 64}, 409, "FIXTURE_CONTEXT_MISMATCH"),
    ({"evidence_text": EVIDENCE + " "}, 409, "FIXTURE_EVIDENCE_MISMATCH"),
    ({"expected_storage_revision": 1}, 409, "SESSION_REVISION_CONFLICT"),
    ({"expected_storage_revision": True}, 422, "INVALID_DECISION_REQUEST"),
    ({"fixture_mode": False}, 422, "INVALID_DECISION_REQUEST"),
    ({"provider": "caller-controlled"}, 422, "INVALID_DECISION_REQUEST"),
    ({"request_id": None}, 422, "INVALID_DECISION_REQUEST"),
    ({"evidence_text": "é" * 32_769}, 409, "FIXTURE_INPUT_TOO_LARGE"),
])
def test_preflight_refusal_does_not_execute_or_write(fixture_host, changes, status, code):
    _, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    client = http.client_for(replace(config, fixture_runner=_ForbiddenRunner()))
    snapshot = _snapshot(config)
    response = _post(client, command, "fixture-observations", _body(view, **changes))
    assert response.status_code == status, response.text
    assert response.json()["detail"]["code"] == code
    assert _snapshot(config) == snapshot
    assert list(config.fixture_runner.config.output_root.iterdir()) == []


@pytest.mark.parametrize("headers,status", [({}, 401), ({"Authorization": "Bearer wrong"}, 403)])
def test_authentication_before_json_storage_or_execution(fixture_host, monkeypatch, headers, status):
    client, _, command, _ = fixture_host

    def forbidden(*args, **kwargs):
        pytest.fail("Unauthorized fixture request opened storage")

    monkeypatch.setattr(api, "SqliteGovernanceUnitOfWork", forbidden)
    response = client.post(start.PREFIX + "/fixture-observations", params={"session_id": command["session_id"]},
                           headers=headers, content="malformed private evidence")
    assert response.status_code == status
    assert "private evidence" not in response.text
    assert response.headers["cache-control"] == "no-store"


def test_revision_exhaustion_and_unconfigured_runner_refuse_before_execution(fixture_host):
    _, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    before = _snapshot(config)
    offline = http.client_for(replace(config, fixture_runner=None))
    unavailable = _post(offline, command, "fixture-observations", _body(view))
    assert unavailable.status_code == 503
    assert unavailable.json()["detail"]["code"] == "FIXTURE_RUNNER_UNAVAILABLE"
    assert _snapshot(config) == before
    maximum = 9_223_372_036_854_775_807
    _sql(config, "UPDATE council_sessions SET storage_revision=? WHERE session_id=?",
         (maximum, command["session_id"]))
    before = _snapshot(config)
    guarded = http.client_for(replace(config, fixture_runner=_ForbiddenRunner()))
    exhausted = _post(guarded, command, "fixture-observations", _body(view, expected_storage_revision=maximum))
    assert exhausted.status_code == 409, exhausted.text
    assert exhausted.json()["detail"]["code"] == "SESSION_REVISION_EXHAUSTED"
    assert _snapshot(config) == before


def test_changed_revision_during_real_run_keeps_competing_write(fixture_host):
    client, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    winner = {}

    class ConcurrentWriteRunner:
        def run(self, captured):
            result = config.fixture_runner.run(captured)
            assert result.is_ok, result
            response = _post(client, command, "attendance", {
                "context_digest": view["context_digest"], "request_id": "competing-attendance",
                "target_type": "SEAT", "target_id": "A", "presence": "ABSENT",
                "previous_report_sequence": view["attendance"]["entries"][-1]["sequence"],
            })
            assert response.status_code == 200, response.text
            winner["view"], winner["snapshot"] = response.json(), _snapshot(config)
            return result

    raced = http.client_for(replace(config, fixture_runner=ConcurrentWriteRunner()))
    refused = _post(raced, command, "fixture-observations", _body(view))
    assert refused.status_code == 409, refused.text
    assert refused.json()["detail"]["code"] == "SESSION_REVISION_CONFLICT"
    assert _read(client, command) == winner["view"]
    assert _snapshot(config) == winner["snapshot"]
    assert winner["view"]["fixture_observations"] == []
    assert list(config.fixture_runner.config.output_root.rglob("receipt.json"))


def test_sql_rollback_retains_no_record_and_original_command_can_retry(fixture_host):
    client, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    body = _body(view)
    snapshot = _snapshot(config)
    _sql(config, """CREATE TRIGGER refuse_fixture BEFORE UPDATE OF fixture_observations_json
        ON council_sessions BEGIN SELECT RAISE(ABORT, 'injected fixture write refusal'); END""")
    failed = _post(client, command, "fixture-observations", body)
    assert failed.status_code == 503, failed.text
    assert failed.json()["detail"]["code"] == "DECISION_STORAGE_UNAVAILABLE"
    assert _snapshot(config) == snapshot
    assert list(config.fixture_runner.config.output_root.rglob("receipt.json"))
    _sql(config, "DROP TRIGGER refuse_fixture")
    after = _accepted(fixture_host, body)
    assert after["storage_revision"] == view["storage_revision"] + 1
    assert len(after["fixture_observations"]) == 1


def test_stored_corruption_and_session_transplant_refuse_without_writes(fixture_host):
    client, config, command, _ = fixture_host
    body = _body(_prepared(fixture_host))
    _accepted(fixture_host, body)
    original = _snapshot(config)["council_sessions"][0]["fixture_observations_json"]
    mutations = []
    for location, value in (("sequence", True), ("input_json", "{}"),
                            ("command_digest", "f" * 64), ("record_digest", "f" * 64)):
        altered = json.loads(original)
        altered["entries"][0][location] = value
        mutations.append(json.dumps(altered))
    altered = json.loads(original)
    altered["entries"][0]["result"]["artifacts"][0]["content_b64"] = base64.b64encode(b"{}").decode()
    mutations.append(json.dumps(altered))
    mutations.append(original.replace('"schema":', '"schema":"duplicate", "schema":', 1))
    for altered in mutations:
        _sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?",
             (altered, command["session_id"]))
        before = _snapshot(config)
        for response in (start.read(client, command), _post(client, command, "fixture-observations", body)):
            assert response.status_code == 500, response.text
            assert response.json()["detail"]["code"] == "INVALID_STORED_FIXTURE_OBSERVATIONS"
        assert _snapshot(config) == before
    _sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?",
         (original, command["session_id"]))
    sibling = {**command, "session_id": "different-session"}
    assert start.create(client, sibling).status_code == 201
    _sql(config, "UPDATE council_sessions SET fixture_observations_json=? WHERE session_id=?",
         (original, sibling["session_id"]))
    before = _snapshot(config)
    response = start.read(client, sibling)
    assert response.status_code == 500, response.text
    assert response.json()["detail"]["code"] == "INVALID_STORED_FIXTURE_OBSERVATIONS"
    assert _snapshot(config) == before


def test_valid_native_records_cannot_be_spliced_across_fixture_histories(fixture_host):
    client, config, command, _ = fixture_host
    initial = _prepared(fixture_host)
    first = _accepted(fixture_host, _body(initial))
    second_body = _body(first, request_id="fixture-second")
    second = _accepted(fixture_host, second_body)
    original = json.loads(_snapshot(config)["council_sessions"][0]["fixture_observations_json"])

    # Rewind only this owned fixture's journal/revision to create a second genuine
    # first-record branch. Every admitted record still comes from the native runner.
    _sql(config, "UPDATE council_sessions SET fixture_observations_json=NULL, storage_revision=? WHERE session_id=?",
         (initial["storage_revision"], command["session_id"]))
    alternate = _accepted(fixture_host, _body(initial, request_id="alternate-first"))
    assert _read(http.client_for(config), command) == alternate
    alternate_entry = alternate["fixture_observations"][0]
    assert alternate_entry["record_digest"] != original["entries"][0]["record_digest"]
    original_second = original["entries"][1]
    prior, = json.loads(original_second["input_json"])["prior_fixtures"]
    assert prior["record_digest"] == original["entries"][0]["record_digest"]

    original["entries"][0] = alternate_entry
    assert original["entries"][1] == second["fixture_observations"][1]
    _sql(config, "UPDATE council_sessions SET fixture_observations_json=?, storage_revision=? WHERE session_id=?",
         (json.dumps(original), second["storage_revision"], command["session_id"]))
    before = _snapshot(config)
    responses = (start.read(client, command), _post(client, command, "fixture-observations", second_body))
    assert [response.status_code for response in responses] == [500, 500]
    for response in responses:
        assert response.json()["detail"]["code"] == "INVALID_STORED_FIXTURE_OBSERVATIONS"
    assert _snapshot(config) == before


def test_nullable_migration_preserves_legacy_session_without_inventing_records(fixture_host):
    client, config, command, _ = fixture_host
    before = _prepared(fixture_host)
    rows = _snapshot(config)
    _sql(config, "ALTER TABLE council_sessions DROP COLUMN fixture_observations_json")
    assert _read(http.client_for(config), command) == before
    after = _snapshot(config)
    assert after["governance_events"] == rows["governance_events"]
    assert after["governance_outbox"] == rows["governance_outbox"]
    for row, original in zip(after["council_sessions"], rows["council_sessions"], strict=True):
        assert row["fixture_observations_json"] is None
        assert {k: v for k, v in row.items() if k != "fixture_observations_json"} == {
            k: v for k, v in original.items() if k != "fixture_observations_json"}


def test_wrong_native_pin_refuses_without_creating_attempt(fixture_host):
    from omega_engine_governance.infrastructure.council_deliberation.woland_fixture_runner import (
        NativeCouncilFixtureRunner,
    )

    _, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    runner = NativeCouncilFixtureRunner(replace(config.fixture_runner.config, native_host_sha256=Digest.sha256("0" * 64)))
    before = _snapshot(config)
    response = _post(http.client_for(replace(config, fixture_runner=runner)), command, "fixture-observations", _body(view))
    assert response.status_code == 503, response.text
    assert response.json()["detail"]["code"] == "FIXTURE_HOST_MISMATCH"
    assert _snapshot(config) == before
    assert list(runner.config.output_root.iterdir()) == []


@pytest.mark.parametrize("fault", ["external-returned-path", "artifact-tamper"])
def test_fault_injected_after_real_native_success_is_not_admitted(fixture_host, tmp_path, monkeypatch, fault):
    from omega_engine_governance.infrastructure.council_deliberation import (
        woland_fixture_runner as adapter,
    )
    from omega_engine_operations.domain.rop.result import Ok

    client, config, command, _ = fixture_host
    view = _prepared(fixture_host)
    original_build = adapter.build_woland_swarm
    sentinel = tmp_path / "outside-sentinel.json"
    sentinel.write_bytes(b"Do not consume this outside artifact")
    ran = []

    def build_with_post_execution_fault(*args, **kwargs):
        actual_swarm = original_build(*args, **kwargs)

        class FaultAfterRealRun:
            def run_bout(self, *args, **kwargs):
                result = actual_swarm.run_bout(*args, **kwargs)
                assert result.is_ok, result
                ran.append(result.unwrap().outcome.receipt_id)
                wrapper = result.unwrap()
                if fault == "artifact-tamper":
                    Path(wrapper.outcome.summary_path).write_bytes(b"{}")
                    return result
                return Ok(replace(wrapper, outcome=replace(wrapper.outcome, receipt_path=str(sentinel))))

        return FaultAfterRealRun()

    monkeypatch.setattr(adapter, "build_woland_swarm", build_with_post_execution_fault)
    before = _snapshot(config)
    response = _post(client, command, "fixture-observations", _body(view))
    assert len(ran) == 1
    assert response.status_code == 503, response.text
    assert response.json()["detail"]["code"] == "FIXTURE_EVIDENCE_INVALID"
    assert _snapshot(config) == before
    assert sentinel.read_bytes() == b"Do not consume this outside artifact"
