"""Real PFP task binding around Woland gateway/IDE/native transport seams.

All model responses are explicitly synthetic. No network, new ledger or model
verdict is used; existing gateway accounting and native checker ownership remain.
"""

import base64
from copy import deepcopy
from hashlib import sha256
import json
from types import SimpleNamespace

import pytest

from omega_engine_operations.domain.rop.result import Err, Ok
from omega_engine_pfp.infrastructure.seat_transport.anthropic_messages import AnthropicMessagesTransport
from omega_engine_pfp.infrastructure.task_turn import PfpTurnRefusal, prepare_task_turn
from omega_engine_woland.domain.providers.types import CandidateRequest, DecodingParamsV1, Provider
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.domain.researcher.models import Dispatch
from omega_engine_woland.infrastructure.dialogue.providers import (
    CallableDialogueProvider, GeminiDialogueProvider, OpenRouterDialogueProvider,
    resolve_dialogue_provider_from_environment,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    code_rust_propose_default_route, run_propose_for_route,
)
from omega_engine_woland.infrastructure.researcher.symbol_game_dispatch import SymbolGameModelDispatch


def _reply(public, answer="synthetic proposal", **changes):
    value = {key: public[key] for key in ("task_id", "attempt_id", "input_sha256")}
    return json.dumps({**value, "answer": answer, **changes})


def test_current_ide_gets_prepared_prompt_and_keeps_raw_unverified_result():
    calls = []
    def current_ide(speaker, user, system):
        calls.append((speaker, user, system))
        public = json.loads(user)
        assert json.loads(public["input"]["prompt"])["cue"] == "original cue"
        assert "response schema" in system
        return _reply(public, "«Synthetic dialogue.»")
    adapter = CallableDialogueProvider(current_ide)
    assert adapter.generate("Woland", "original cue", "original context") == Ok("«Synthetic dialogue.»")
    assert len(calls) == 1
    checked = adapter.last_pfp_result
    assert checked["evidence_grade"] == "UNVERIFIED"
    assert checked["status"] == "PROVIDER_COMPLETED"
    assert json.loads(base64.b64decode(checked["raw_reply_base64"]))["answer"] == "«Synthetic dialogue.»"


@pytest.mark.parametrize("bad", ["malformed", "task_id", "attempt_id", "input_sha256"])
def test_current_ide_rejects_malformed_or_wrong_binding_without_retry(bad):
    calls = []
    def current_ide(speaker, user, system):
        calls.append(user)
        return "not JSON" if bad == "malformed" else _reply(json.loads(user), **{bad: "wrong"})
    adapter = CallableDialogueProvider(current_ide)
    result = adapter.generate("Woland", "cue")
    assert isinstance(result, Err) and result.error.code == "DIALOGUE_PFP_REPLY_INVALID"
    assert len(calls) == 1
    assert not adapter.last_pfp_result["schema_valid"]
    assert "pfp_result" in dict(result.error.details)


def test_current_ide_invalid_unicode_is_retained_as_a_refusal():
    calls = []
    def current_ide(speaker, user, system):
        calls.append(user)
        return "\ud800"
    adapter = CallableDialogueProvider(current_ide)
    result = adapter.generate("Woland", "cue")
    assert isinstance(result, Err) and result.error.code == "DIALOGUE_PFP_REPLY_INVALID"
    assert len(calls) == 1
    assert adapter.last_pfp_result["reason"] == "INVALID_COMPLETION_UNICODE"
    assert adapter.last_pfp_result["schema_valid"] is False
    assert base64.b64decode(adapter.last_pfp_result["raw_reply_base64"]) == b"\xed\xa0\x80"


def test_openrouter_dialogue_requires_accounting_and_has_no_native_fallback():
    assert OpenRouterDialogueProvider("credential").generate("Woland", "cue").error.code == "DIALOGUE_GATEWAY_REQUIRED"
    retired = resolve_dialogue_provider_from_environment({"GEMINI_API_KEY": "credential"})
    assert isinstance(retired, GeminiDialogueProvider)
    assert retired.generate("Woland", "cue").error.code == "DIALOGUE_NATIVE_GEMINI_RETIRED"


def test_openrouter_dialogue_uses_the_injected_gateway(pfp_prose_fixture):
    gateway = OearsLlmGateway.builtin()
    adapter = resolve_dialogue_provider_from_environment(
        {"OPENROUTER_API_KEY": "credential"}, gateway=gateway)
    result = adapter.generate("Woland", "cue")
    assert isinstance(result, Ok)
    assert gateway.policy.budget.spent_microusd > 0
    assert adapter.last_pfp_result["binding"]["task_id"] == "woland-dialogue"
    assert adapter.last_pfp_result["evidence_grade"] == "UNVERIFIED"


def test_openrouter_dialogue_refuses_unbudgeted_gateway_before_send():
    from omega_engine_woland.infrastructure.providers.gateway import unbudgeted_gateway

    calls = []
    gateway = unbudgeted_gateway(
        provider=Provider.OPENROUTER,
        model="vendor/model",
        transport=lambda *args: calls.append(args),
        max_output_tokens=256,
    )
    adapter = OpenRouterDialogueProvider(model="vendor/model", gateway=gateway)
    result = adapter.generate("Woland", "cue")
    assert isinstance(result, Err)
    assert result.error.code == "DIALOGUE_ACCOUNTED_GATEWAY_REQUIRED"
    assert calls == [] and adapter.last_pfp_result is None


def test_openrouter_dialogue_keeps_enclosing_run_allowance(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway

    gateway, provider = make_gateway(tmp_path, max_calls=1, answer="Synthetic dialogue")
    adapter = OpenRouterDialogueProvider(model="vendor/model", gateway=gateway)
    assert adapter.generate("Woland", "cue") == Ok("Synthetic dialogue")
    result = adapter.generate("Hella", "another cue")
    assert isinstance(result, Err)
    assert "CALL_ALLOWANCE_EXHAUSTED" in result.error.message
    assert len(provider.calls) == 1
    with gateway.ledger.transaction(gateway.limit) as state:
        assert state["spent"] == 1 and len(state["attempts"]) == 1


def test_openrouter_dialogue_unknown_cost_stops_the_same_run(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway

    gateway, provider = make_gateway(tmp_path, cost=None, answer="Unsettled dialogue")
    adapter = OpenRouterDialogueProvider(model="vendor/model", gateway=gateway)
    result = adapter.generate("Woland", "cue")
    assert isinstance(result, Err) and result.error.code == "DIALOGUE_PFP_REPLY_INVALID"
    assert adapter.last_pfp_result["raw_reply_base64"]
    result = adapter.generate("Hella", "another cue")
    assert isinstance(result, Err) and "UNRECONCILED_ATTEMPT" in result.error.message
    assert len(provider.calls) == 1


def test_openrouter_dialogue_durable_gateway_retains_action_and_wire(tmp_path):
    from omega_engine_pfp.tests.test_durable_run_budget import MODEL, SyntheticTransport, bind

    class DialogueTransport(SyntheticTransport):
        def dispatch(self, admitted):
            response = json.loads(super().dispatch(admitted))
            response["choices"][0]["message"]["content"] = _reply(
                json.loads(admitted.request.user), "Durable synthetic dialogue"
            )
            return json.dumps(response).encode()

    gateway, provider = bind(tmp_path, DialogueTransport(), max_calls=1)
    adapter = OpenRouterDialogueProvider(model=MODEL, gateway=gateway)
    assert adapter.generate("Woland", "cue") == Ok("Durable synthetic dialogue")
    binding = adapter.last_pfp_result["binding"]
    retained = gateway.raw_reply(binding["attempt_id"])
    assert json.loads(retained)["choices"][0]["message"]["content"] == (
        base64.b64decode(adapter.last_pfp_result["raw_reply_base64"]).decode()
    )
    reopened, other = bind(tmp_path, DialogueTransport(), max_calls=1)
    result = OpenRouterDialogueProvider(model=MODEL, gateway=reopened).generate("Hella", "cue")
    assert isinstance(result, Err) and "CALL_ALLOWANCE_EXHAUSTED" in result.error.message
    assert len(provider.calls) == 1 and other.calls == []
    assert reopened.raw_reply(binding["attempt_id"]) == retained


def test_stage_keeps_gateway_decoding_accounting_and_independent_check_scope(pfp_prose_fixture, monkeypatch):
    for key in ("OEARS_USE_LOCAL_PROPOSE", "OEARS_DEFAULT_PROPOSE_PROVIDER", "OEARS_DEFAULT_PROPOSE_MODEL"):
        monkeypatch.delenv(key, raising=False)
    gateway = OearsLlmGateway.builtin()
    original_complete = gateway.complete
    calls = []
    def observed(request, **options):
        calls.append((request, options))
        return original_complete(request, **options)
    monkeypatch.setattr(gateway, "complete", observed)
    decoding = DecodingParamsV1(thinking="disabled", allow_fallbacks=False)
    response, receipt = run_propose_for_route(gateway, code_rust_propose_default_route(),
        CandidateRequest("Implement a finite task", "original prompt", decoding=decoding))
    assert len(calls) == 1
    sent, options = calls[0]
    assert sent.decoding is decoding
    assert json.loads(sent.user)["input"]["prompt"] == "original prompt"
    assert options["provider"] is Provider.OPENROUTER
    assert gateway.policy.budget.spent_microusd == receipt["budget"]["cost_microusd"] > 0
    assert receipt["pfp"]["binding"]["task_id"] == "woland-stage:code_stage_1_rust_propose"
    assert receipt["pfp"]["evidence_grade"] == "UNVERIFIED"
    assert receipt["candidate"]["authority_effect"] == response.authority_effect == "None"


@pytest.mark.parametrize("bad", ["malformed", "task_id", "attempt_id", "input_sha256"])
def test_bad_stage_reply_is_charged_retained_and_never_retried(monkeypatch, bad):
    import omega_engine_woland.infrastructure.providers.gateway as provider_module
    original_payload = provider_module.fixture_openai_compat_payload
    calls = []
    def payload(request, **options):
        calls.append(request)
        reply = original_payload(request, **options)
        reply["choices"][0]["message"]["content"] = (
            "malformed" if bad == "malformed" else _reply(json.loads(request.user), **{bad: "wrong"}))
        return reply
    monkeypatch.setattr(provider_module, "fixture_openai_compat_payload", payload)
    gateway = OearsLlmGateway.builtin()
    with pytest.raises(PfpTurnRefusal) as failure:
        run_propose_for_route(gateway, code_rust_propose_default_route(), CandidateRequest("s", "u"))
    assert len(calls) == 1
    assert not failure.value.checked["schema_valid"]
    assert failure.value.checked["raw_reply_base64"]
    assert gateway.policy.budget.spent_microusd > 0
    assert failure.value.budget_receipt.cost_microusd == gateway.policy.budget.spent_microusd
    assert failure.value.candidate.content.encode() == base64.b64decode(
        failure.value.checked["raw_reply_base64"])


class _NativeHost:
    def __init__(self, bad=None):
        self.calls = []
        self.bad = bad

    def invoke_runtime_with_file(self, action, payload, *, file_action):
        self.calls.append((action, deepcopy(payload), file_action))
        request = payload["request"]
        final = request["messages"][-1]["content"]
        public = json.loads(final[-1]["text"] if type(final) is list else final.split("\n\n")[-1])
        text = "malformed" if self.bad == "malformed" else _reply(public,
            '{"stage":"original research contract"}', **({self.bad: "wrong"} if self.bad else {}))
        return Ok({"success": True, "result": {"refusal": None, "outcome": {
            "dispatch": "REPLIED", "response": {"text": text, "usage": {"input_tokens": 10, "output_tokens": 20}},
            "raw": {"path": "persisted-provider.json", "sha256": "sha256:" + "1" * 64},
            "metered_cost_microusd": 7, "quote_microusd": 20,
        }}})


def _dispatcher(host):
    return SymbolGameModelDispatch(AnthropicMessagesTransport(
        observations=[], at_utc="2026-10-12T00:00:00.000000Z", host=host))


def test_native_dispatch_preserves_options_history_budget_and_raw_identity():
    host = _NativeHost()
    adapter = _dispatcher(host)
    messages = [
        {"role": "user", "content": "original question"},
        {"role": "assistant", "content": [{"type": "redacted_thinking", "data": "verbatim"}]},
        {"role": "user", "content": [{"type": "text", "text": "continue"}]},
    ]
    request = dict(model="claude-model", max_tokens=500, system="research role", messages=messages,
        custom_tools=[{"name": "finite_tool", "description": "original", "input_schema": {"type": "object"}}],
        disable_parallel_tool_use=True, container="original-container")
    original = deepcopy(request)
    outcome = adapter.send(request, raw_dir="run/round", raw_name="stage-1-attempt-1.json", ceiling_microusd=20).value
    assert request == original
    action, sent, file_action = host.calls[0]
    assert action == "anthropic_messages" and file_action == "anthropic_messages_file"
    assert sent["request"]["messages"][:2] == messages[:2]
    assert sent["request"]["messages"][2]["content"][0] == messages[2]["content"][0]
    for name in ("custom_tools", "container", "disable_parallel_tool_use", "model", "max_tokens"):
        assert sent["request"][name] == original[name]
    assert sent["ceiling_microusd"] == 20 and sent["raw_name"] == "stage-1-attempt-1.json"
    assert outcome.dispatch is Dispatch.REPLIED and outcome.refusal is None
    assert outcome.text == '{"stage":"original research contract"}'
    assert outcome.raw_sha256 == "sha256:" + "1" * 64
    assert outcome.metered_cost_microusd == 7
    assert adapter.last_pfp_result["evidence_grade"] == "UNVERIFIED"


@pytest.mark.parametrize("bad", ["malformed", "task_id", "attempt_id", "input_sha256"])
def test_bad_native_reply_remains_replied_for_settlement_and_independent_rejection(bad):
    host = _NativeHost(bad)
    adapter = _dispatcher(host)
    outcome = adapter.send(dict(model="m", max_tokens=16, messages=[{"role": "user", "content": "x"}]),
        raw_dir="run", raw_name="stage-1.json", ceiling_microusd=20).value
    assert len(host.calls) == 1
    assert outcome.dispatch is Dispatch.REPLIED
    assert outcome.text is None and outcome.refusal["code"] == "PFP_RESEARCH_REPLY_INVALID"
    assert outcome.raw_path == "persisted-provider.json" and outcome.metered_cost_microusd == 7
    assert adapter.last_pfp_result["raw_reply_base64"]


class _UnicodeNativeHost(_NativeHost):
    def __init__(self, tmp_path, text, *, escaped_answer=False, cost=7):
        super().__init__()
        self.path = tmp_path / "provider.json"
        self.text, self.escaped_answer, self.cost = text, escaped_answer, cost

    def invoke_runtime_with_file(self, action, payload, *, file_action):
        result = super().invoke_runtime_with_file(action, payload, file_action=file_action)
        outcome = result.value["result"]["outcome"]
        if self.escaped_answer:
            envelope = json.loads(outcome["response"]["text"])
            envelope["answer"] = self.text
            text = json.dumps(envelope, ensure_ascii=True)
        elif self.text == "Valid α🙂":
            envelope = json.loads(outcome["response"]["text"])
            envelope["answer"] = self.text
            text = json.dumps(envelope, ensure_ascii=False)
        else:
            text = self.text
        self.completion = text
        outcome["response"]["text"] = text
        self.wire = json.dumps({"content": [{"type": "text", "text": text}],
            "usage": outcome["response"]["usage"]}, ensure_ascii=True).encode("utf-8")
        self.path.write_bytes(self.wire)
        outcome["raw"] = {"path": str(self.path), "sha256": "sha256:" + sha256(self.wire).hexdigest()}
        outcome["metered_cost_microusd"] = self.cost
        return result


@pytest.mark.parametrize("text,escaped_answer,cost", [
    ("\ud800", False, 7), ("\udfff", False, None),
    ("\ud800", True, 0), ("\udfff", True, None),
    ("Valid α🙂", False, 7),
])
def test_native_unicode_reply_keeps_original_wire_and_charged_occurrence(tmp_path, text, escaped_answer, cost):
    host = _UnicodeNativeHost(tmp_path, text, escaped_answer=escaped_answer, cost=cost)
    adapter = _dispatcher(host)
    sent = adapter.send(dict(model="m", max_tokens=16, messages=[{"role": "user", "content": "x"}]),
        raw_dir=str(tmp_path), raw_name="stage-1.json", ceiling_microusd=20)
    assert isinstance(sent, Ok)
    outcome = sent.value
    assert len(host.calls) == 1 and outcome.dispatch is Dispatch.REPLIED
    assert outcome.raw_path == str(host.path)
    assert host.path.read_bytes() == host.wire
    assert outcome.raw_sha256 == "sha256:" + sha256(host.wire).hexdigest()
    assert outcome.usage == {"input_tokens": 10, "output_tokens": 20}
    assert outcome.metered_cost_microusd == cost and outcome.quote_microusd == 20
    checked = adapter.last_pfp_result
    completion_bytes = host.completion.encode("utf-8", errors="surrogatepass")
    assert base64.b64decode(checked["raw_reply_base64"]) == completion_bytes
    assert checked["raw_reply_sha256"] == sha256(completion_bytes).hexdigest()
    assert outcome.raw_sha256 != "sha256:" + checked["raw_reply_sha256"]
    if text == "Valid α🙂":
        assert outcome.text == text and outcome.refusal is None
        assert checked["schema_valid"] and checked["failure_class"] == "NONE"
    else:
        assert outcome.text is None and outcome.refusal["code"] == "PFP_RESEARCH_REPLY_INVALID"
        if escaped_answer:
            assert checked["schema_valid"] and checked["failure_class"] == "NONE"
            assert outcome.refusal["message"] == "INVALID_ANSWER_UNICODE"
        else:
            assert checked["schema_valid"] is False
            assert checked["reason"] == "INVALID_COMPLETION_UNICODE"
            assert checked["raw_reply_encoding"] == "utf-8-surrogatepass"


def test_research_parent_records_invalid_unicode_as_failed_paid_reply(tmp_path, monkeypatch):
    from omega_engine_woland.use_cases.researcher.researcher_swarm import ResearchLoopUseCase

    host = _UnicodeNativeHost(tmp_path, "\ud800", escaped_answer=True)
    adapter = _dispatcher(host)
    loop = object.__new__(ResearchLoopUseCase)
    loop._dispatcher = adapter
    commands, records = [], []
    snapshot = SimpleNamespace(checkpoint={"state": {"ledger": {
        "reservations": {"reservation": {"state": "PENDING"}}}}})
    loop._custody = SimpleNamespace(raw_dir=lambda *args: str(tmp_path),
        append=lambda run_id, name, row: records.append(row) or Ok(None))
    loop._host = SimpleNamespace(validate_response=lambda *args: pytest.fail("invalid Unicode reached host judge"))
    monkeypatch.setattr(loop, "_occurrence", lambda *args: Ok(("round", "occurrence")))
    monkeypatch.setattr(loop, "_reserve", lambda *args: Ok(("reservation", snapshot)))
    monkeypatch.setattr(loop, "_apply", lambda run_id, command: commands.append(command) or Ok(snapshot))
    result = loop.dispatch("run", stage=1, attempt=1,
        request=dict(model="m", max_tokens=16, messages=[{"role": "user", "content": "x"}]),
        ceiling_microusd=20, token_bound=16)
    assert isinstance(result, Ok) and result.value.accepted is False
    assert len(host.calls) == 1
    assert commands[0] == {"command": "settle", "idempotency_key": "reservation", "tokens": 30, "cost_microusd": 7}
    assert commands[1]["command"] == "record" and commands[1]["failed"] is True
    assert records[0]["raw_path"] == str(host.path)
    assert records[0]["raw_sha256"] == "sha256:" + sha256(host.wire).hexdigest()
    assert "PFP_RESEARCH_REPLY_INVALID: INVALID_ANSWER_UNICODE" in records[0]["violations"][0]


@pytest.mark.parametrize("dispatch", ["NOT_SENT", "OUTCOME_UNKNOWN", "REPLIED"])
def test_existing_native_provider_failure_keeps_its_dispatch_and_accounting(dispatch, monkeypatch):
    host = _NativeHost()
    def failure(action, payload, *, file_action):
        return Ok({"success": True, "result": {"refusal": None, "outcome": {
            "dispatch": dispatch, "refusal": {"code": "ORIGINAL_PROVIDER_FAILURE", "message": "original"},
            "raw": {"path": "persisted-provider.json", "sha256": "sha256:" + "2" * 64},
            "quote_microusd": 20,
        }}})
    monkeypatch.setattr(host, "invoke_runtime_with_file", failure)
    adapter = _dispatcher(host)
    result = adapter.send(dict(model="m", max_tokens=16, messages=[{"role": "user", "content": "x"}]),
        raw_dir="run", raw_name="stage-1.json", ceiling_microusd=20).value
    assert result.dispatch.value == dispatch
    assert result.refusal["code"] == "ORIGINAL_PROVIDER_FAILURE"
    assert result.quote_microusd == 20
    assert adapter.last_pfp_result is None


def test_replay_checks_retained_raw_and_bindings_without_any_transport():
    prepared = prepare_task_turn(system="research role", user="original task",
        task_id="woland-stage:code_stage_1_rust_propose", attempt_id="attempt-1")
    record = prepared.check(_reply(json.loads(prepared.prompt.user)).encode())
    assert prepared.replay(record) == record
    wrong = deepcopy(record)
    wrong["binding"]["task_id"] = "different task"
    with pytest.raises(ValueError, match="REPLAY_BINDING_MISMATCH"):
        prepared.replay(wrong)
    wrong = deepcopy(record)
    wrong["raw_reply_base64"] = base64.b64encode(b"modified").decode()
    with pytest.raises(ValueError, match="REPLAY_RAW_MISMATCH"):
        prepared.replay(wrong)
