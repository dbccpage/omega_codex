"""Legacy facades must use the actual accounted PFP boundary, without live fallback."""

import base64
import json

import pytest

from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers.adapters import model_backends as mb
from omega_engine_woland.infrastructure.providers.adapters.sakana_adapter import (
    ConfigurationRefusal,
    SakanaOpenRouterAdapter,
)
from omega_engine_woland.infrastructure.providers.llm_gateway import (
    DEFAULT_BUDGET_LIMIT_MICROUSD,
)


def test_api_key_only_cannot_dispatch_or_resolve_credentials(monkeypatch):
    assert DEFAULT_BUDGET_LIMIT_MICROUSD == mb.DEFAULT_BUDGET_LIMIT_MICROUSD
    monkeypatch.setattr(mb, "resolve_credential", lambda *a, **k: pytest.fail("credential lookup"))
    monkeypatch.setattr("urllib.request.urlopen", lambda *a, **k: pytest.fail("raw dispatch"))
    backend = mb.get_backend("openrouter", model="vendor/model", api_key="synthetic")
    with pytest.raises(ProviderError, match="PFP_ACCOUNTED_GATEWAY_REQUIRED"):
        backend.complete("public task")
    assert backend.total_cost_usd == 0


def test_actual_binding_and_messages_reach_one_accounted_gateway(tmp_path):
    gateway, provider = make_gateway(tmp_path, answer="answer", max_output_tokens=256)
    backend = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    messages = [{"role": "system", "content": "original system"},
        {"role": "user", "content": "public task"}]
    receipt = backend.complete_with_receipt(messages)
    assert receipt.content == "answer" and backend.call_history == [receipt]
    sent = json.loads(provider.calls[0].user)
    assert json.loads(sent["input"]["prompt"]) == messages
    assert backend.last_turn["pfp"]["failure_class"] == "NONE"
    assert base64.b64decode(backend.last_turn["provider_wire"]["raw_reply_base64"]) == provider.raw


@pytest.mark.parametrize("raw", ["not-json", '{"task_id":"wrong","attempt_id":"wrong",'
    '"input_sha256":"0000000000000000000000000000000000000000000000000000000000000000",'
    '"answer":"answer"}'])
def test_invalid_pfp_reply_retains_wire_and_cost_without_returning_it(tmp_path, raw):
    gateway, provider = make_gateway(tmp_path, raw_content=raw, max_output_tokens=256)
    backend = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    with pytest.raises(ProviderError, match="PFP_"):
        backend.complete("public task")
    assert len(provider.calls) == len(backend.turn_history) == 1
    assert backend.last_receipt.content == raw
    assert backend.total_cost_usd == 0.000001
    assert base64.b64decode(backend.last_turn["provider_wire"]["raw_reply_base64"]) == provider.raw


def test_unknown_cost_retained_and_stops_following_call(tmp_path):
    gateway, provider = make_gateway(tmp_path, answer="answer", cost=None, max_output_tokens=256)
    backend = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    with pytest.raises(ProviderError, match="CompletedCostUnknown"):
        backend.complete("first")
    assert backend.last_receipt.cost_usd is None and backend.total_cost_usd is None
    assert backend.last_receipt.cost_status == "unreported"
    with pytest.raises(ProviderError, match="UNRECONCILED_ATTEMPT"):
        backend.complete("second")
    assert len(provider.calls) == 1 and backend.total_cost_usd is None


def test_ambiguous_send_without_reply_never_looks_free(tmp_path):
    gateway, provider = make_gateway(tmp_path, max_output_tokens=256)
    calls = []
    def timeout(*args, **kwargs):
        calls.append(args)
        raise TimeoutError("synthetic ambiguous dispatch")
    provider.complete_result = timeout
    backend = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    with pytest.raises(ProviderError, match="TimeoutError"):
        backend.complete("first")
    assert len(calls) == 1 and not backend.call_history
    assert backend.total_cost_usd is None and backend.last_turn["attempted"]
    with pytest.raises(ProviderError, match="UNRECONCILED_ATTEMPT"):
        backend.complete("second")
    assert len(calls) == 1


def test_restart_facades_share_gateway_allowance(tmp_path):
    gateway, provider = make_gateway(tmp_path, answer="answer", max_calls=1, max_output_tokens=256)
    first = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    assert first.complete("first") == "answer"
    second = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    with pytest.raises(ProviderError, match="CALL_ALLOWANCE_EXHAUSTED"):
        second.complete("second")
    assert len(provider.calls) == 1


def test_sakana_preserves_temperature_and_actual_wire(tmp_path):
    gateway, provider = make_gateway(tmp_path, model="sakana/fugu-ultra-v2", answer="answer",
        max_output_tokens=256)
    backend = SakanaOpenRouterAdapter(gateway=gateway, max_tokens=256, temperature=0.7)
    assert backend.complete_chat([{"role": "user", "content": "public task"}]) == "answer"
    assert provider.calls[0].decoding.temperature == 0.7
    assert base64.b64decode(backend.last_turn["provider_wire"]["raw_reply_base64"]) == provider.raw
    assert backend.call_history[0].cost_usd == 0.000001


def test_unsupported_live_routes_refuse_before_credential_discovery(monkeypatch):
    monkeypatch.setattr(mb, "resolve_credential", lambda *a, **k: pytest.fail("credential lookup"))
    monkeypatch.setattr("urllib.request.urlopen", lambda *a, **k: pytest.fail("raw dispatch"))
    with pytest.raises(ProviderError, match="ANTHROPIC.*UNSUPPORTED"):
        mb.AnthropicBackend()
    with pytest.raises(ConfigurationRefusal, match="DIRECT_SAKANA.*UNSUPPORTED"):
        SakanaOpenRouterAdapter(direct_sakana=True, api_key="synthetic")
    assert "DRY-RUN" in SakanaOpenRouterAdapter(direct_sakana=True, dry_run=True).complete("offline")


def test_known_cost_hard_gateway_returns_checked_answer_without_releasing_hold(tmp_path):
    from omega_engine_pfp.tests.test_durable_run_budget import MODEL, SyntheticTransport, bind

    class BoundTransport(SyntheticTransport):
        def dispatch(self, admitted):
            self.calls.append(admitted)
            public = json.loads(admitted.request.user)
            content = json.dumps({**{key: public[key] for key in (
                "task_id", "attempt_id", "input_sha256")}, "answer": "checked answer"})
            self.raw = json.dumps({"id": "generation-" + admitted.attempt_id,
                "model": admitted.model, "choices": [{"message": {"content": content}}],
                "usage": {"prompt_tokens": 8, "completion_tokens": 4, "cost": "0.001"}}).encode()
            return self.raw

    gateway, transport = bind(tmp_path, BoundTransport())
    backend = mb.get_backend("openrouter", model=MODEL, max_tokens=20, gateway=gateway)
    assert backend.complete("public task") == "checked answer"
    assert len(transport.calls) == 1 and backend.last_turn["pfp"]["failure_class"] == "NONE"
    assert backend.last_turn["attempt_state"] == "CompletedPendingSettlement"
    assert backend.total_cost_usd == 0.001 and gateway.budget.spent_microusd == 10_000
    assert backend.last_turn["attempt_claim"]["state"] == "completed_pending"
    assert base64.b64decode(backend.last_turn["provider_wire"]["raw_reply_base64"]) == transport.raw


@pytest.mark.parametrize("kind", ["estimated", "hard-with-wire"])
def test_cancellation_retains_attempt_and_propagates_original_exception(tmp_path, kind):
    calls = []
    if kind == "estimated":
        gateway, provider = make_gateway(tmp_path, max_output_tokens=256)
        cancellation = KeyboardInterrupt("local cancellation")
        def cancel(*args, **kwargs):
            calls.append(args)
            raise cancellation
        provider.complete_result = cancel
        backend = mb.get_backend("openrouter", model="vendor/model", max_tokens=256, gateway=gateway)
    else:
        from omega_engine_pfp.tests.test_durable_run_budget import MODEL, SyntheticTransport, bind
        cancellation = SystemExit("local cancellation")
        cancellation.reply_bytes = b'{"error":"retained cancellation wire"}'
        class CancelTransport(SyntheticTransport):
            def dispatch(self, admitted):
                calls.append(admitted)
                raise cancellation
        gateway, _ = bind(tmp_path, CancelTransport())
        backend = SakanaOpenRouterAdapter(model=MODEL, max_tokens=20, gateway=gateway)
    with pytest.raises(type(cancellation)) as caught:
        backend.complete("public task")
    assert caught.value is cancellation and len(calls) == 1
    assert backend.total_cost_usd is None and not backend.call_history
    assert len(backend.turn_history) == 1 and backend.last_turn["attempted"]
    assert backend.last_turn["attempt_claim"]["state"] == "outcome_unknown"
    if kind == "hard-with-wire":
        assert base64.b64decode(backend.last_turn["provider_wire"]["raw_reply_base64"]) == cancellation.reply_bytes
    with pytest.raises(ProviderError, match="UNRECONCILED_ATTEMPT|RUN_RECONCILIATION_REQUIRED"):
        backend.complete("later task")
    assert len(calls) == 1
