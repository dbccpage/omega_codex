"""Completion facade contracts through actual accounted PFP fixtures; no vendor calls."""
import json
from dataclasses import replace

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers import http
from omega_engine_woland.infrastructure.providers.adapters.model_backends import (
    AnthropicBackend,
    get_backend,
)


@pytest.fixture
def wire(monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", "synthetic-only")
    monkeypatch.setenv("OPENROUTER_API_KEY", "synthetic-only")
    replies, calls = [], []
    def send(method, url, headers, body, timeout, limit, *, answer_schema=None):
        calls.append((json.loads(body) if body else None, timeout))
        value = replies.pop(0)
        if isinstance(value, BaseException):
            raise value
        return 200, json.dumps(value).encode()
    monkeypatch.setattr(http, "exchange", send)
    return replies, calls


@pytest.fixture
def accounted(tmp_path):
    def create(*, costs=(0.000001,), generation="gen-test-12345", raw_content=None, **usage):
        gateway, provider = make_gateway(tmp_path, model="test-model", answer="ok",
            max_output_tokens=256, raw_content=raw_content)
        send = provider.complete_result
        def reply(request, **options):
            result = send(request, **options)
            index = len(provider.calls) - 1
            cost = costs[min(index, len(costs) - 1)]
            candidate = replace(result.value.candidate, cost_usd=cost,
                generation_id=f"{generation}-{index}" if index else generation,
                input_tokens=usage.get("prompt_tokens", 42),
                output_tokens=usage.get("completion_tokens", 18))
            body = json.loads(provider.raw)
            body["model"] = "observed-model"
            body["id"] = candidate.generation_id
            body["usage"] = {"prompt_tokens": candidate.input_tokens,
                "completion_tokens": candidate.output_tokens, "total_tokens": 60, **usage}
            if cost is not None:
                body["usage"]["cost"] = cost
            provider.raw = json.dumps(body).encode()
            return Ok(replace(result.value, candidate=candidate, reply_bytes=provider.raw))
        provider.complete_result = reply
        return get_backend("openrouter", model="test-model", max_tokens=256, gateway=gateway), provider
    return create


@pytest.mark.parametrize("style", ["direct", "cot"])
def test_anthropic_preserves_condition_as_unsupported_refusal(wire, style):
    with pytest.raises(ProviderError, match="ANTHROPIC_LIVE_UNSUPPORTED"):
        AnthropicBackend(model="test-model", style=style)
    assert not wire[1]


def test_anthropic_does_not_repeat_failed_request_with_changed_settings(wire):
    wire[0].append(TimeoutError("synthetic timeout"))
    with pytest.raises(ProviderError, match="ANTHROPIC_LIVE_UNSUPPORTED"):
        AnthropicBackend(model="test-model").complete("problem")
    assert not wire[1]


def test_anthropic_refusal_is_preserved(wire):
    with pytest.raises(ProviderError, match="ANTHROPIC_LIVE_UNSUPPORTED"):
        AnthropicBackend().complete("problem")
    assert not wire[1]


def test_openrouter_uses_bounded_requests_and_refuses_invalid_empty_response(accounted):
    backend, provider = accounted(raw_content="")
    with pytest.raises(ProviderError, match="PFP_"):
        backend.complete("problem")
    assert backend.last_turn["request"]["max_tokens"] == 256
    assert len(provider.calls) == 1


def test_openrouter_default_model_is_cheap(wire, monkeypatch):
    monkeypatch.delenv("OPENROUTER_MODEL", raising=False)
    monkeypatch.delenv("OPENROUTER_CASCADE_MODELS", raising=False)
    backend = get_backend("openrouter")
    assert backend.model == "openai/gpt-4o-mini"
    assert backend.name == "openrouter:openai/gpt-4o-mini:direct"


def test_openrouter_tracks_usage_and_cost(accounted):
    backend, provider = accounted(provider_metadata="retained")
    receipt = backend.complete_with_receipt("query")
    assert (receipt.content, receipt.generation_id) == ("ok", "gen-test-12345")
    assert receipt.model == "observed-model"
    assert (receipt.prompt_tokens, receipt.completion_tokens, receipt.total_tokens) == (42, 18, 60)
    assert receipt.cost_usd == backend.total_cost_usd == 0.000001
    assert backend.total_tokens == 60
    assert backend.call_history == [receipt]
    assert backend.last_receipt == receipt
    assert receipt.raw_usage["provider_metadata"] == "retained"
    assert receipt.raw_usage["cost"] == 0.000001
    assert len(provider.calls) == 1


def test_openrouter_zero_cost_is_not_replaced_by_total_cost(accounted):
    backend, _ = accounted(costs=(0.0,), total_cost=9)
    assert backend.complete_with_receipt("query").cost_usd == 0


def test_openrouter_missing_cost_is_unknown_not_free(accounted):
    backend, _ = accounted(costs=(None,), generation="gen-silent")
    with pytest.raises(ProviderError, match="CompletedCostUnknown"):
        backend.complete_with_receipt("query")
    receipt = backend.last_receipt
    assert receipt.cost_usd is None and receipt.cost_status == "unreported"
    assert backend.total_cost_usd is None
    assert backend.unreported_cost_generation_ids == ("gen-silent",)


def test_openrouter_reported_cost_is_marked_and_summed(accounted):
    backend, _ = accounted(costs=(0.000001, 0.0))
    first, second = backend.complete_with_receipt("a"), backend.complete_with_receipt("b")
    assert (first.cost_status, second.cost_status) == ("provider_reported", "provider_reported")
    assert backend.total_cost_usd == 0.000001
    assert backend.unreported_cost_generation_ids == ()


def test_one_unreported_call_makes_the_total_unknown(accounted):
    backend, _ = accounted(costs=(0.000001, None), generation="gen-b")
    backend.complete("a")
    with pytest.raises(ProviderError, match="CompletedCostUnknown"):
        backend.complete("b")
    assert backend.total_cost_usd is None
    assert backend.unreported_cost_generation_ids == ("gen-b-1",)


def test_openrouter_cascade_models_env_var_order(wire, monkeypatch):
    monkeypatch.setenv("OPENROUTER_CASCADE_MODELS", "model-a, model-b, model-c")
    assert get_backend("openrouter").cascade_models == ("model-a", "model-b", "model-c")


def test_generation_lookup_binds_identity_and_zero(monkeypatch, wire):
    def send(method, url, headers, body, timeout, limit):
        return 200, b'{"data":{"id":"gen-zero","total_cost":0}}'
    monkeypatch.setattr(http, "exchange", send)
    backend = get_backend("openrouter", model="test-model", api_key="synthetic-only")
    assert backend.fetch_generation_cost("gen-zero") == 0
    assert backend.fetch_generation_cost("gen-other") is None
