"""Tests for OpenAI-compatible request body builder and generation reconciler. AuthorityEffect: None."""

from __future__ import annotations

from fractions import Fraction
from pathlib import Path

import pytest

from omega_engine_woland.domain.providers.budget import BudgetController
from omega_engine_woland.domain.providers.model_registry import (
    OPEN_WEIGHT_CEILING_PARAMETERS,
    ModelParameterCeilingRefused,
)
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ChatMessage,
    DecodingParamsV1,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.generation_reconciler import GenerationReconciler
from omega_engine_woland.infrastructure.providers.model_registry import load_model_registry
from omega_engine_woland.infrastructure.providers.openai_compat import build_openai_compat_body


def test_build_openai_compat_body_basic():
    req = CandidateRequest(system="You are an assistant.", user="Solve this.")
    body = build_openai_compat_body(req, model="test-model", max_tokens=256)
    assert body["model"] == "test-model"
    assert body["max_tokens"] == 256
    assert body["messages"] == [
        {"role": "system", "content": "You are an assistant."},
        {"role": "user", "content": "Solve this."},
    ]
    assert "seed" not in body
    assert "provider" not in body


def test_build_openai_compat_body_with_messages_and_decoding():
    messages = (
        ChatMessage(role="system", content="System rule"),
        ChatMessage(role="user", content="Step 1"),
        ChatMessage(role="assistant", content="Step 1 done"),
        ChatMessage(role="user", content="Step 2"),
    )
    dec = DecodingParamsV1(
        seed=42,
        temperature=Fraction(7, 10),
        top_p=Fraction(95, 100),
        response_format={"type": "json_object"},
        logit_bias={"1024": 5},
        grammar="root ::= [a-z]+",
        allow_fallbacks=False,
        require_parameters=True,
    )
    req = CandidateRequest(messages=messages, decoding=dec)
    body = build_openai_compat_body(req, model="qwen/qwen-2.5-7b-instruct", max_tokens=512)

    assert body["model"] == "qwen/qwen-2.5-7b-instruct"
    assert len(body["messages"]) == 4
    assert body["messages"][2] == {"role": "assistant", "content": "Step 1 done"}
    assert body["seed"] == 42
    assert body["temperature"] == pytest.approx(0.7)
    assert body["top_p"] == pytest.approx(0.95)
    assert body["response_format"] == {"type": "json_object"}
    assert body["logit_bias"] == {"1024": 5}
    assert body["grammar"] == "root ::= [a-z]+"
    assert body["provider"] == {
        "allow_fallbacks": False,
        "require_parameters": True,
    }


def test_openrouter_disables_reasoning_when_thinking_is_disabled():
    dec = DecodingParamsV1(
        temperature=Fraction(0, 1),
        thinking="disabled",
        allow_fallbacks=False,
        require_parameters=False,
    )
    body = build_openai_compat_body(
        CandidateRequest(system="Use only the facts in the task.", user="Compute I.", decoding=dec),
        model="deepseek/deepseek-v4.1-flash",
        max_tokens=160,
    )
    assert body["reasoning"] == {"enabled": False}

    with pytest.raises(ProviderConfigError):
        build_openai_compat_body(
            CandidateRequest(user="Compute I.", decoding=dec),
            model="deepseek/deepseek-v4.1-flash",
            max_tokens=160,
            provider=Provider.ANTHROPIC,
        )


def test_strict_pfp_response_schema_and_disabled_thinking_reach_actual_wire(monkeypatch):
    from omega_engine_woland.infrastructure.providers import http
    from omega_engine_woland.infrastructure.providers.openai_compat import OpenAiCompatTransport
    from omega_engine_woland.use_cases.providers.completion import request_digest

    schema = {"type": "object", "additionalProperties": False,
        "properties": {"answer": {"type": "string"}}, "required": ["answer"]}
    constrained = CandidateRequest("Exact system", "Exact input",
        decoding=DecodingParamsV1(thinking="disabled", response_format={"type": "json_schema",
            "json_schema": {"name": "pfp_role_v1", "strict": True, "schema": schema}}))
    # The operator's later mutation cannot alter the admitted wire or digest.
    original_digest = request_digest(constrained)
    schema["properties"]["answer"]["type"] = "integer"
    assert request_digest(constrained) == original_digest
    assert request_digest(CandidateRequest("Exact system", "Exact input")) != original_digest
    bodies = []
    declarations = []

    def post_json(url, headers, body, timeout, *, answer_schema=None):
        bodies.append(body)
        declarations.append(answer_schema)
        return b"retained wire"

    monkeypatch.setattr(http, "post_json", post_json)
    transport = OpenAiCompatTransport(Provider.OPENROUTER, api_key="synthetic-not-a-vendor-key", max_tokens=256)
    assert transport(Provider.OPENROUTER, "vendor/model", constrained) == b"retained wire"
    assert declarations == [{"type": "string"}]
    assert bodies[0]["reasoning"] == {"enabled": False}
    assert bodies[0]["provider"] == {"allow_fallbacks": False, "require_parameters": True}
    assert bodies[0]["response_format"]["json_schema"]["strict"] is True
    assert bodies[0]["response_format"]["json_schema"]["schema"]["properties"]["answer"]["type"] == "string"
    assert bodies[0]["messages"] == [
        {"role": "system", "content": "Exact system"}, {"role": "user", "content": "Exact input"}]


def test_build_openai_compat_body_validation_errors():
    req = CandidateRequest(user="Hello")
    with pytest.raises(ProviderConfigError):
        build_openai_compat_body(req, model="")
    with pytest.raises(ProviderConfigError):
        build_openai_compat_body(req, model="model", max_tokens=0)


def test_model_registry_json_file_loading():
    json_path = (
        Path(__file__).resolve().parents[2] / "infrastructure" / "providers" / "model_registry_v1.json"
    )
    assert json_path.is_file(), f"Expected JSON at {json_path}"
    registry = load_model_registry(json_path)

    # Llama 3.3 70B is admitted under ceiling
    spec_70b = registry.admit_under_ceiling(
        Provider.OPENROUTER, "meta-llama/llama-3.3-70b-instruct", OPEN_WEIGHT_CEILING_PARAMETERS
    )
    assert spec_70b.total_parameters == 70_000_000_000
    assert spec_70b.open_weights is True

    # Qwen 2.5 72B is strictly refused (72B > 70B)
    with pytest.raises(ModelParameterCeilingRefused) as exc:
        registry.admit_under_ceiling(
            Provider.OPENROUTER, "qwen/qwen-2.5-72b-instruct", OPEN_WEIGHT_CEILING_PARAMETERS
        )
    assert exc.value.code == "MODEL_OVER_PARAMETER_CEILING"

    # DeepSeek v4 flash is refused (undisclosed)
    with pytest.raises(ModelParameterCeilingRefused) as exc:
        registry.admit_under_ceiling(
            Provider.OPENROUTER, "deepseek/deepseek-v4-flash", OPEN_WEIGHT_CEILING_PARAMETERS
        )
    assert exc.value.code == "MODEL_SIZE_UNDISCLOSED"


def test_generation_reconciler_micro_usd_debit():
    budget = BudgetController(100_000)  # 100,000 micro-USD = $0.10
    reconciler = GenerationReconciler(budget)

    # Simulated OpenRouter generation endpoint response
    # 0.00051536 USD -> 515.36 micro-USD -> ceil gives 516 micro-USD
    api_payload = {
        "data": {
            "id": "gen-12345",
            "model": "meta-llama/llama-3.3-70b-instruct",
            "total_cost": 0.00051536,
            "tokens_prompt": 1288,
            "tokens_completion": 1208,
            "native_tokens_prompt": 1288,
            "native_tokens_completion": 1208,
        }
    }
    reconciliation = reconciler.reconcile(api_payload)
    assert reconciliation.generation_id == "gen-12345"
    assert reconciliation.cost_microusd == 516
    assert reconciliation.tokens_prompt == 1288
    assert reconciliation.tokens_completion == 1208
    assert reconciliation.billed_cost_usd == Fraction(516, 1_000_000)
    assert budget.spent_microusd == 516


def test_transport_preserves_raw_body_with_explicit_credentials(monkeypatch):
    import json

    from omega_engine_woland.infrastructure.providers import http
    from omega_engine_woland.infrastructure.providers.openai_compat import OpenAiCompatTransport
    raw = b' {"choices": [{"message": {"content": "op<<1100><liftreq>>"}}]} \n'
    calls = []
    def send(method, url, headers, body, timeout, limit, *, answer_schema=None):
        assert answer_schema is None
        calls.append((headers, body))
        return 200, raw[:limit + 1]
    monkeypatch.setenv("OPENROUTER_API_KEY", "unused-environment-key")
    monkeypatch.setattr(http, "exchange", send)
    transport = OpenAiCompatTransport(Provider.OPENROUTER, api_key="explicit-test-key")
    request = CandidateRequest(messages=(ChatMessage("user", "op<<1100><liftreq>>"),))
    assert transport(Provider.OPENROUTER, "fixture-model", request) == raw
    assert len(calls) == 1
    assert calls[0][0]["Authorization"] == "Bearer explicit-test-key"
    assert json.loads(calls[0][1])["messages"] == [{"role": "user", "content": "op<<1100><liftreq>>"}]
    with pytest.raises(ProviderConfigError):
        OpenAiCompatTransport(Provider.OPENROUTER, api_key="")


def test_transport_refuses_oversized_prompt_before_dispatch(monkeypatch):
    import urllib.request

    from omega_engine_governance.domain.ingress.limits import MAX_PROVIDER_PROMPT_BYTES
    from omega_engine_woland.domain.providers.types import PromptTooLarge
    from omega_engine_woland.infrastructure.providers.openai_compat import OpenAiCompatTransport
    calls = []
    monkeypatch.setattr(urllib.request, "urlopen", lambda *args, **kwargs: calls.append(args))
    transport = OpenAiCompatTransport(Provider.OPENROUTER, api_key="test-only")
    with pytest.raises(PromptTooLarge):
        transport(Provider.OPENROUTER, "fixture-model", CandidateRequest(user="x" * (MAX_PROVIDER_PROMPT_BYTES + 1)))
    assert not calls
