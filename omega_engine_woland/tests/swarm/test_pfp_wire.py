"""W03 public dispatch and profile controls with an actual loopback relay."""

from __future__ import annotations

import base64
import copy
import json
import shutil
import threading
from contextlib import contextmanager
from dataclasses import replace
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from types import SimpleNamespace

import pytest
from fastapi import FastAPI
from fastapi.testclient import TestClient

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_pfp.infrastructure.estimated_gateway import EstimatedBudgetGateway
from omega_engine_pfp.infrastructure.task_turn import prepare_task_turn
from omega_engine_woland.domain.providers.attempt import RetryClass, TransportFailure
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    DecodingParamsV1,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.entrypoints.research.http_api import (
    configure_oears,
    create_research_router,
)
from omega_engine_woland.infrastructure.providers import http
from omega_engine_woland.infrastructure.providers.anthropic_messages import AnthropicTransport
from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway
from omega_engine_woland.infrastructure.providers.openai_compat import OpenAiCompatTransport

ROOT = Path(__file__).resolve().parents[3]
MODEL = "local/w03"
PROVIDERS = (Provider.OPENROUTER, Provider.OPENAI, Provider.ANTHROPIC)


@contextmanager
def recording_provider():
    state = SimpleNamespace(calls=[], replies=[], answer="A checked local proposal.", raw_completion=None, status=200, raw_provider_body=None)

    class Handler(BaseHTTPRequestHandler):
        def do_POST(self):
            raw = self.rfile.read(int(self.headers["Content-Length"]))
            body = json.loads(raw)
            state.calls.append({"raw": raw, "body": body, "path": self.path})
            user = next(item["content"] for item in body["messages"] if item["role"] == "user")
            packet = json.loads(user)
            envelope = {key: packet[key] for key in ("task_id", "attempt_id", "input_sha256")}
            envelope["answer"] = state.answer
            completion = state.raw_completion if state.raw_completion is not None else json.dumps(envelope, ensure_ascii=False)
            if self.path.endswith("/messages"):
                reply = {"id": "w03-local", "model": MODEL,
                         "content": [{"type": "text", "text": completion}],
                         "stop_reason": "end_turn",
                         "usage": {"input_tokens": 10, "output_tokens": 20}}
            else:
                reply = {"id": "w03-local", "model": MODEL,
                         "choices": [{"message": {"role": "assistant", "content": completion},
                                      "finish_reason": "stop"}],
                         "usage": {"prompt_tokens": 10, "completion_tokens": 20,
                                   "cost": "0.000003"}}
            output = state.raw_provider_body if state.raw_provider_body is not None else json.dumps(reply, ensure_ascii=False).encode()
            state.replies.append(output)
            self.send_response(state.status)
            self.send_header("Content-Type", "application/json")
            self.send_header("Content-Length", str(len(output)))
            self.end_headers()
            self.wfile.write(output)

        def log_message(self, *_args):
            pass

    server = ThreadingHTTPServer(("127.0.0.1", 0), Handler)
    state.url = f"http://127.0.0.1:{server.server_address[1]}"
    thread = threading.Thread(target=server.serve_forever, daemon=True)
    thread.start()
    try:
        yield state
    finally:
        server.shutdown()
        server.server_close()
        thread.join(timeout=5)
        assert thread.is_alive() is False


@pytest.fixture
def recorder():
    with recording_provider() as state:
        yield state


def prepared():
    return prepare_task_turn(
        system="Exercise the declared W03 response.",
        user="Return a scoped local proposal.",
        task_id="w03-task",
        attempt_id="w03-attempt",
        answer_schema={"type": "string", "minLength": 1},
    )


def request_for(turn):
    return CandidateRequest(
        system=turn.prompt.system,
        user=turn.prompt.user,
        decoding=DecodingParamsV1(
            response_format={"type": "json_schema", "json_schema": {
                "name": "pfp_task_turn", "strict": True, "schema": turn.prompt.response_schema}},
        ),
    )


def transport_for(provider, recorder):
    if provider == Provider.ANTHROPIC:
        return AnthropicTransport(api_key="local-fixture", base_url=recorder.url, timeout=10)
    return OpenAiCompatTransport(
        provider, api_key="local-fixture", base_url=recorder.url, max_tokens=128, timeout=10,
    )


def completion(raw, provider):
    body = json.loads(raw)
    if provider == Provider.ANTHROPIC:
        return body["content"][0]["text"]
    return body["choices"][0]["message"]["content"]


def capture_native(monkeypatch, transform=None):
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost

    calls = []
    original = RustSymbolGameHost.invoke_runtime_with_file

    def observed(host, action, payload, *, file_action):
        checked = copy.deepcopy(payload)
        if transform is not None:
            checked = transform(checked)
        calls.append({"action": action, "payload": checked})
        return original(host, action, checked, file_action=file_action)

    monkeypatch.setattr(RustSymbolGameHost, "invoke_runtime_with_file", observed)
    return calls


@pytest.mark.parametrize("provider", PROVIDERS)
def test_pfp_dispatch_schema_valid_route_sends_once(recorder, monkeypatch, provider):
    turn = prepared()
    native = capture_native(monkeypatch)
    transport = transport_for(provider, recorder)
    admitted = SimpleNamespace(
        provider=provider, model=MODEL, request=request_for(turn), max_output_tokens=128,
    )
    raw = transport.dispatch(admitted)
    assert len(recorder.calls) == 1
    assert len(native) == 1
    assert native[0]["action"] == "provider_http"
    assert native[0]["payload"]["pfp_answer_schema"] == turn.prompt.response_schema["properties"]["answer"]
    checked = turn.check_completion(completion(raw, provider))
    assert checked["schema_valid"] is True
    assert checked["failure_class"] == "NONE"
    assert checked["answer"] == "A checked local proposal."
    assert turn.replay(checked)["raw_reply_sha256"] == checked["raw_reply_sha256"]
    assert len(recorder.calls) == 1


@pytest.mark.parametrize("provider", PROVIDERS)
@pytest.mark.parametrize("mutation", ("schema", "task_id", "attempt_id", "input_sha256", "missing-schema"))
def test_pfp_dispatch_schema_wrong_schema_sends_zero(recorder, monkeypatch, provider, mutation):
    def alter(payload):
        if mutation == "schema":
            payload["pfp_answer_schema"] = {"type": "integer"}
        elif mutation == "missing-schema":
            payload.pop("pfp_answer_schema", None)
        else:
            body = json.loads(payload["body_utf8"])
            user = next(item for item in body["messages"] if item["role"] == "user")
            packet = json.loads(user["content"])
            packet[mutation] = "0" * 64 if mutation == "input_sha256" else "another-binding"
            user["content"] = json.dumps(packet)
            payload["body_utf8"] = json.dumps(body)
        return payload

    capture_native(monkeypatch, alter)
    admitted = SimpleNamespace(
        provider=provider, model=MODEL, request=request_for(prepared()), max_output_tokens=128,
    )
    with pytest.raises(TransportFailure) as refusal:
        transport_for(provider, recorder).dispatch(admitted)
    assert refusal.value.dispatch == "NOT_SENT"
    assert refusal.value.retry == RetryClass.TERMINAL
    assert refusal.value.code == "PROVIDER_RELAY_NOT_PFP"
    assert recorder.calls == []


@pytest.mark.parametrize("provider", PROVIDERS)
def test_pfp_dispatch_wrong_actual_reply_preserves_one_send(recorder, provider):
    turn = prepared()
    recorder.answer = 37
    admitted = SimpleNamespace(
        provider=provider, model=MODEL, request=request_for(turn), max_output_tokens=128,
    )
    raw = transport_for(provider, recorder).dispatch(admitted)
    checked = turn.check_completion(completion(raw, provider))
    assert len(recorder.calls) == 1
    assert checked["schema_valid"] is False
    assert checked["failure_class"] == "TASK_ENVELOPE"
    assert json.loads(base64.b64decode(checked["raw_reply_base64"]))["answer"] == 37
    assert turn.replay(checked)["schema_valid"] is False
    assert len(recorder.calls) == 1


def accounted_gateway(tmp_path, recorder):
    transport = transport_for(Provider.OPENROUTER, recorder)
    gateway = unbudgeted_gateway(
        provider=Provider.OPENROUTER, model=MODEL, transport=transport, max_output_tokens=128,
    )
    return EstimatedBudgetGateway(
        gateway, model=MODEL,
        price={"catalog_sha256": "w03-fixture-price",
               "row": {"id": MODEL, "pricing": {"prompt": "0.0000001",
                                                "completion": "0.0000001"}}},
        limit_microusd=50000, max_calls=2, accounting_path=tmp_path / "budget.sqlite3",
    )


def test_selected_profile_checks_pfp_recorder(tmp_path, recorder, monkeypatch):
    gateway = accounted_gateway(tmp_path, recorder)
    native = capture_native(monkeypatch)
    configure_oears(store_root=tmp_path / "jobs", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    response = TestClient(app).post(
        "/api/woland/research/candidate",
        json={"system": "Exercise the W03 profile.", "user": "Offer a scoped result.",
              "provider": "openrouter", "model": MODEL},
    )
    assert response.status_code == 200, response.text
    result = response.json()
    assert len(recorder.calls) == 1
    assert len(native) == 1
    wire = recorder.calls[0]["body"]
    assert wire["response_format"]["json_schema"]["strict"] is True
    declared = native[0]["payload"]["pfp_answer_schema"]
    assert declared == {"type": "string", "minLength": 1, "$id": "urn:pfp:answer:9ac136edb99a2063b3091602181c8d2022fdccb5b514991319d58544c2e57e95"}
    checked = result["pfp"]
    assert checked["schema_valid"] is True
    assert checked["failure_class"] == "NONE"
    assert result["candidate"]["content"] == "A checked local proposal."
    assert result["authority_effect"] == "None"
    assert (tmp_path / "budget.sqlite3").is_file()
    actual_completion = json.loads(recorder.replies[0])["choices"][0]["message"]["content"].encode()
    assert base64.b64decode(checked["raw_reply_base64"]) == actual_completion
    user = json.loads(next(item["content"] for item in wire["messages"] if item["role"] == "user"))
    turn = prepare_task_turn(
        system="Exercise the W03 profile.", user="Offer a scoped result.",
        task_id="research-ui-candidate", attempt_id=user["attempt_id"],
    )
    assert turn.binding == checked["binding"]
    replayed = turn.replay(checked)
    assert replayed["schema_valid"] is True
    assert replayed["answer"] == result["candidate"]["content"]
    assert len(recorder.calls) == 1
    with gateway.ledger.transaction(gateway.limit) as ledger:
        assert len(ledger["attempts"]) == 1
        assert ledger["spent"] == 3
        action_id = checked["binding"]["attempt_id"]
        attempt = ledger["attempts"][action_id]
        claim = ledger["action_claims"][action_id]
        assert attempt["state"] == claim["state"] == "settled"
        assert attempt["actual"] == claim["charged"] == 3
        assert attempt["provider_attempt_id"] == claim["provider_attempt_id"]
        assert claim["generation_id"] == "w03-local"
    assert gateway.raw_reply(action_id) == recorder.replies[0]


def test_pfp_dispatch_schema_decision_vectors(tmp_path, monkeypatch):
    import omega_engine_woland.infrastructure.providers.gateway as module
    from omega_engine_pfp.infrastructure.task_turn import complete_task_turn
    from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway

    original = module.fixture_openai_compat_payload
    seen = []

    def observe(request, *, provider, model):
        seen.append(request)
        return original(request, provider=provider, model=model)

    monkeypatch.setattr(module, "fixture_openai_compat_payload", observe)
    request = CandidateRequest("W03 default decoding.", "Return a local result.")
    complete_task_turn(OearsLlmGateway.builtin(), request,
                       task_id="w03-default", attempt_id="w03-default-attempt")
    assert len(seen) == 1
    assert seen[0].decoding is not None
    assert http.declared_answer_schema(seen[0]) == {"type": "string", "minLength": 1, "$id": "urn:pfp:answer:9ac136edb99a2063b3091602181c8d2022fdccb5b514991319d58544c2e57e95"}
    assert request.decoding is None


def test_pfp_route_census_decision_vectors():
    from omega_engine_woland.domain.research.dispatch_profile import (
        RESEARCH_PFP_PROFILE,
        validate_research_dispatch_profile,
    )

    accepted = validate_research_dispatch_profile(RESEARCH_PFP_PROFILE)
    assert isinstance(accepted, Ok) is True
    assert accepted.value == RESEARCH_PFP_PROFILE
    bad = replace(RESEARCH_PFP_PROFILE, schema_version="woland.research-dispatch.v999")
    refused = validate_research_dispatch_profile(bad)
    assert isinstance(refused, Err) is True
    assert refused.error.code == "PFP_ROUTE_PROFILE_UNSUPPORTED"


def test_pfp_route_census_mediated_edges_resolve():
    from omega_engine_pfp.infrastructure.architecture_fitness import woland_pfp_route_violations
    from omega_engine_woland.domain.research.dispatch_profile import RESEARCH_PFP_PROFILE

    assert woland_pfp_route_violations(ROOT) == ()
    assert RESEARCH_PFP_PROFILE.routes == (
        ("candidate", "complete_task_turn"), ("propose", "complete_task_turn"),
    )


@pytest.mark.parametrize(("fixture_source", "expected_finding"), (
    ("import requests\ndef send():\n    return requests.post('http://127.0.0.1')\n",
     "omega_engine_woland/use_cases/w03_direct.py: direct SDK/HTTP client import bypasses PFP provider composition"),
    ("from omega_engine_woland.infrastructure.providers.http import post_json\n"
     "def send():\n    return post_json('http://127.0.0.1', {}, {}, 1)\n",
     "omega_engine_woland/use_cases/w03_direct.py:send: direct I/O outside the reviewed transport/metadata owner"),
))
def test_pfp_route_census_unbound_edge_refused(tmp_path, recorder, fixture_source, expected_finding):
    from omega_engine_pfp.infrastructure.architecture_fitness import (
        WOLAND_PFP_ROUTES,
        woland_pfp_route_violations,
    )
    from omega_engine_woland.domain.research.dispatch_profile import RESEARCH_PFP_PROFILE

    source = tmp_path / "source"
    for relative in (*WOLAND_PFP_ROUTES,
                     "omega_engine/crates_rs/omega_symbol_game/src/woland_host.rs"):
        destination = source / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / relative, destination)
    direct = source / "omega_engine_woland/use_cases/w03_direct.py"
    direct.parent.mkdir(parents=True, exist_ok=True)
    direct.write_text(fixture_source, encoding="utf-8")
    findings = woland_pfp_route_violations(source)
    assert findings == (expected_finding,)
    bad = replace(RESEARCH_PFP_PROFILE,
                  routes=(*RESEARCH_PFP_PROFILE.routes, ("w03_direct", "requests.post")))
    gateway = accounted_gateway(tmp_path, recorder)
    with pytest.raises(ProviderConfigError, match="PFP_ROUTE_UNBOUND"):
        configure_oears(store_root=tmp_path / "jobs", gateway=gateway, dispatch_profile=bad)
    assert recorder.calls == []
    assert (tmp_path / "jobs").exists() is False

@pytest.mark.parametrize("mode", ("wrong-kind", "malformed"))
def test_research_http_bad_reply_keeps_settled_attempt(tmp_path, recorder, mode):
    if mode == "wrong-kind":
        recorder.answer = 37
    else:
        recorder.raw_completion = '{"answer":'
    gateway = accounted_gateway(tmp_path, recorder)
    configure_oears(store_root=tmp_path / "jobs", gateway=gateway)
    app = FastAPI()
    app.include_router(create_research_router())
    response = TestClient(app).post("/api/woland/research/candidate", json={
        "system": "Keep failed completion custody.", "user": "Offer a result.",
        "provider": "openrouter", "model": MODEL,
    })
    assert response.status_code == 400, response.text
    checked = response.json()["detail"]["pfp"]
    assert checked["schema_valid"] is False
    assert checked["failure_class"] == "TASK_ENVELOPE"
    assert len(recorder.calls) == 1
    raw = json.loads(recorder.replies[0])["choices"][0]["message"]["content"].encode()
    assert base64.b64decode(checked["raw_reply_base64"]) == raw
    action_id = checked["binding"]["attempt_id"]
    assert gateway.raw_reply(action_id) == recorder.replies[0]
    with gateway.ledger.transaction(gateway.limit) as ledger:
        assert tuple(ledger["attempts"]) == (action_id,)
        assert ledger["attempts"][action_id]["state"] == "settled"
        assert ledger["action_claims"][action_id]["state"] == "settled"
        assert ledger["attempts"][action_id]["actual"] == 3
        assert ledger["spent"] == 3


def test_pfp_dispatch_preserves_caller_decoding(monkeypatch):
    import omega_engine_woland.infrastructure.providers.gateway as module
    from omega_engine_pfp.infrastructure.task_turn import complete_task_turn
    from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway

    original = module.fixture_openai_compat_payload
    seen = []

    def observe(request, *, provider, model):
        seen.append(request)
        return original(request, provider=provider, model=model)

    monkeypatch.setattr(module, "fixture_openai_compat_payload", observe)
    decoding = DecodingParamsV1(seed=7, temperature=0, response_format={"type": "json_object"})
    request = CandidateRequest("Keep the caller options.", "Return a local result.", decoding=decoding)
    complete_task_turn(OearsLlmGateway.builtin(), request,
                       task_id="w03-decoding", attempt_id="w03-decoding-attempt")
    assert len(seen) == 1
    assert seen[0].decoding.seed == 7
    assert seen[0].decoding.temperature == 0
    assert seen[0].decoding.response_format["type"] == "json_schema"
    assert http.declared_answer_schema(seen[0])["type"] == "string"
    assert request.decoding is decoding
    assert dict(decoding.response_format) == {"type": "json_object"}


def test_native_unsent_refusal_releases_only_its_ledger_reservation(tmp_path, recorder, monkeypatch):
    request = request_for(prepared())
    gateway = accounted_gateway(tmp_path, recorder)

    def omit_expected(payload):
        payload["pfp_answer_schema"] = {"type": "integer"}
        return payload

    with monkeypatch.context() as context:
        capture_native(context, omit_expected)
        result = gateway.for_action("w03-attempt").complete_result(
            request, provider=Provider.OPENROUTER, model=MODEL,
        )
    assert isinstance(result, Err)
    assert result.error.cause.dispatch == "NOT_SENT"
    assert result.error.response_metadata()["dispatch"] == "NOT_SENT"
    assert recorder.calls == []
    with gateway.ledger.transaction(gateway.limit) as ledger:
        assert tuple(ledger["attempts"]) == ("w03-attempt",)
        assert ledger["attempts"]["w03-attempt"]["state"] == "not_sent"
        assert ledger["action_claims"]["w03-attempt"]["state"] == "not_sent"
        assert ledger["attempts"]["w03-attempt"]["charged"] == 0
        assert ledger["attempts"]["w03-attempt"]["actual"] == 0
        assert ledger["spent"] == 0
    reopened = accounted_gateway(tmp_path, recorder)
    observed_again = reopened._finish_refused("w03-attempt", result.error)
    assert isinstance(observed_again, Err)
    duplicate = reopened.for_action("w03-attempt").complete_result(
        request, provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(duplicate, Err)
    assert duplicate.error.code == "PFP_ACTION_ALREADY_CLAIMED"
    assert recorder.calls == []
    next_turn = prepare_task_turn(
        system="Use the next declared attempt.", user="Return a local result.",
        task_id="w03-task", attempt_id="w03-next",
    )
    sent = reopened.for_action("w03-next").complete_result(
        request_for(next_turn), provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(sent, Ok)
    assert sent.value.state == "CompletedSettled"
    assert len(recorder.calls) == 1
    with reopened.ledger.transaction(reopened.limit) as ledger:
        assert ledger["attempts"]["w03-attempt"]["state"] == "not_sent"
        assert ledger["attempts"]["w03-next"]["state"] == "settled"
        assert ledger["spent"] == 3


@pytest.mark.parametrize("lost_code", ("HOST_TIMEOUT", "RUNTIME_ARTIFACT_UNAVAILABLE", "HOST_SPAWN_FAILED"))
def test_unknown_native_outcome_retains_hold_across_restart(tmp_path, recorder, monkeypatch, lost_code):
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
    from omega_engine_operations.domain.rop.result import Refusal

    request = request_for(prepared())
    gateway = accounted_gateway(tmp_path, recorder)
    original = RustSymbolGameHost.invoke_runtime_with_file

    def lose_acknowledgement(host, action, payload, *, file_action):
        observed = original(host, action, payload, file_action=file_action)
        assert isinstance(observed, Ok)
        return Err(Refusal(lost_code, "local fixture lost the host acknowledgement"))

    with monkeypatch.context() as context:
        context.setattr(RustSymbolGameHost, "invoke_runtime_with_file", lose_acknowledgement)
        result = gateway.for_action("w03-attempt").complete_result(
            request, provider=Provider.OPENROUTER, model=MODEL,
        )
    assert isinstance(result, Err)
    assert result.error.cause.dispatch == "OUTCOME_UNKNOWN"
    assert len(recorder.calls) == 1
    with gateway.ledger.transaction(gateway.limit) as ledger:
        held = ledger["attempts"]["w03-attempt"]["reserved"]
        assert held > 0
        assert ledger["spent"] == held
        assert ledger["attempts"]["w03-attempt"]["state"] != "not_sent"
    reopened = accounted_gateway(tmp_path, recorder)
    blocked = reopened.for_action("w03-next").complete_result(
        request, provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(blocked, Err)
    assert blocked.error.code == "UNRECONCILED_ATTEMPT"
    assert len(recorder.calls) == 1
    with reopened.ledger.transaction(reopened.limit) as ledger:
        assert tuple(ledger["attempts"]) == ("w03-attempt",)
        assert ledger["spent"] == held


@pytest.mark.parametrize("mode", ("http400-no-usage", "http400-charged", "malformed-wire"))
def test_sent_failures_cannot_release_a_reservation_without_billing(tmp_path, recorder, mode):
    if mode.startswith("http400"):
        recorder.status = 400
    if mode == "http400-no-usage":
        recorder.raw_provider_body = b'{"error":"local fixture rejected request"}'
    elif mode == "malformed-wire":
        recorder.raw_provider_body = b'{'
    gateway = accounted_gateway(tmp_path, recorder)
    result = gateway.for_action("w03-attempt").complete_result(
        request_for(prepared()), provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(result, Err)
    assert len(recorder.calls) == 1
    assert gateway.raw_reply("w03-attempt") == recorder.replies[0]
    if mode.startswith("http400"):
        assert result.error.retry == RetryClass.TERMINAL
        assert result.error.cause.dispatch == "REPLIED"
    with gateway.ledger.transaction(gateway.limit) as ledger:
        row = ledger["attempts"]["w03-attempt"]
        if mode == "http400-charged":
            assert row["state"] == "settled"
            assert row["charged"] == ledger["spent"] == 3
        else:
            assert row["state"] != "not_sent"
            assert ledger["spent"] == row["reserved"]
            assert row["reserved"] > 0


@pytest.mark.parametrize(("schema", "action", "expected_error"), (
    ("omega.symbol-game.runtime-request.v1", "w03_unknown_operation",
     "unsupported runtime action: w03_unknown_operation"),
    ("omega.symbol-game.runtime-request.v999", "provider_http",
     "RUNTIME_REQUEST_SCHEMA_MISMATCH: expected omega.symbol-game.runtime-request.v1, got omega.symbol-game.runtime-request.v999"),
))
def test_symbol_game_selected_wire_versions_refuse_unknown_routes(schema, action, expected_error):
    import subprocess

    from omega_engine_operating_system.adapters.rust_host.ffi import (
        RustSymbolGameHost,
        locate_host_binary,
    )

    location = locate_host_binary(None, RustSymbolGameHost.BINARY_NAME)
    assert isinstance(location, Ok)
    request = {"schema_version": schema, "action": action, "payload": {}}
    process = subprocess.run(
        [str(location.value.binary), "invoke"], input=json.dumps(request).encode(),
        capture_output=True, timeout=60, check=False,
    )
    assert process.returncode == 0, process.stderr.decode(errors="replace")
    response = json.loads(process.stdout)
    assert response["schema_version"] == "omega.symbol-game.runtime-outcome.v1"
    assert response["action"] == action
    assert response["success"] is False
    assert response["result"] is None
    assert response["error"] == expected_error
    assert response["authority_effect"] == "None"

def test_file_cleanup_error_after_real_send_retains_the_hold(tmp_path, recorder, monkeypatch):
    from omega_engine_operating_system.adapters.rust_host import ffi

    turn = prepare_task_turn(
        system="Retain a sent result across artifact cleanup failure.",
        user="\\" * 20000, task_id="w03-cleanup", attempt_id="w03-cleanup-attempt",
    )
    request = request_for(turn)
    gateway = accounted_gateway(tmp_path, recorder)
    original_directory = ffi.tempfile.TemporaryDirectory
    cleanup_failures = []

    @contextmanager
    def failing_cleanup(*args, **kwargs):
        with original_directory(*args, **kwargs) as directory:
            yield directory
        if kwargs.get("prefix") == "omega-runtime-":
            cleanup_failures.append(directory)
            raise OSError("injected cleanup failure after the native response")

    with monkeypatch.context() as context:
        context.setattr(ffi.tempfile, "TemporaryDirectory", failing_cleanup)
        result = gateway.for_action("w03-cleanup-attempt").complete_result(
            request, provider=Provider.OPENROUTER, model=MODEL,
        )
    assert len(recorder.calls) == 1
    assert len(cleanup_failures) == 1
    assert isinstance(result, Err)
    assert result.error.cause.dispatch == "OUTCOME_UNKNOWN"
    with gateway.ledger.transaction(gateway.limit) as ledger:
        row = ledger["attempts"]["w03-cleanup-attempt"]
        hold = row["reserved"]
        assert hold > 0
        assert ledger["spent"] == hold
        assert row["state"] != "not_sent"
    reopened = accounted_gateway(tmp_path, recorder)
    blocked = reopened.for_action("w03-follow-up").complete_result(
        request, provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(blocked, Err)
    assert blocked.error.code == "UNRECONCILED_ATTEMPT"
    assert len(recorder.calls) == 1


def test_post_spawn_oserror_after_real_send_retains_the_hold(tmp_path, recorder, monkeypatch):
    from omega_engine_operating_system.adapters.rust_host import ffi

    gateway = accounted_gateway(tmp_path, recorder)
    request = request_for(prepared())
    original_init = ffi.RustSymbolGameHost.__init__
    original_run = ffi.subprocess.run
    injected = []

    def one_shot(host, *args, **kwargs):
        kwargs["use_daemon"] = False
        original_init(host, *args, **kwargs)

    def fail_after_child(*args, **kwargs):
        completed = original_run(*args, **kwargs)
        raw = kwargs.get("input")
        if raw:
            try:
                action = json.loads(raw).get("action")
            except (ValueError, AttributeError):
                action = None
            if action in ("provider_http", "provider_http_file"):
                injected.append(action)
                raise OSError("injected wait failure after the child response")
        return completed

    with monkeypatch.context() as context:
        context.setattr(ffi.RustSymbolGameHost, "__init__", one_shot)
        context.setattr(ffi.subprocess, "run", fail_after_child)
        result = gateway.for_action("w03-attempt").complete_result(
            request, provider=Provider.OPENROUTER, model=MODEL,
        )
    assert len(recorder.calls) == 1
    assert injected == ["provider_http"]
    assert isinstance(result, Err)
    assert result.error.cause.dispatch == "OUTCOME_UNKNOWN"
    with gateway.ledger.transaction(gateway.limit) as ledger:
        row = ledger["attempts"]["w03-attempt"]
        hold = row["reserved"]
        assert hold > 0
        assert ledger["spent"] == hold
        assert row["state"] != "not_sent"
    reopened = accounted_gateway(tmp_path, recorder)
    blocked = reopened.for_action("w03-follow-up").complete_result(
        request, provider=Provider.OPENROUTER, model=MODEL,
    )
    assert isinstance(blocked, Err)
    assert blocked.error.code == "UNRECONCILED_ATTEMPT"
    assert len(recorder.calls) == 1
