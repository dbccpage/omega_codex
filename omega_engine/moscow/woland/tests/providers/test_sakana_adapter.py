"""Unit tests for Sakana AI / OpenRouter adapter (AuthorityEffect: None)."""

from __future__ import annotations

import pytest

from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
from omega_engine_woland.domain.providers.types import ProviderError
from omega_engine_woland.infrastructure.providers.adapters.model_backends import (
    Backend,
    get_backend,
)
from omega_engine_woland.infrastructure.providers.adapters.sakana_adapter import (
    DEFAULT_SAKANA_MODEL,
    OPENROUTER_BASE_URL,
    SAKANA_DIRECT_BASE_URL,
    ConfigurationRefusal,
    SakanaOpenRouterAdapter,
    ask_sakana,
)


def test_adapter_protocol_conformance():
    adapter = SakanaOpenRouterAdapter(dry_run=True)
    assert isinstance(adapter, Backend)
    assert adapter.name == f"openrouter:{DEFAULT_SAKANA_MODEL}"
    assert adapter.model == "sakana/fugu-ultra-v2"
    assert adapter.base_url == OPENROUTER_BASE_URL


def test_adapter_missing_credentials_refusal(monkeypatch):
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)
    with pytest.raises(ProviderError, match="PFP_ACCOUNTED_GATEWAY_REQUIRED"):
        SakanaOpenRouterAdapter(dry_run=False).complete("public task")


def test_adapter_direct_sakana_missing_credentials(monkeypatch):
    monkeypatch.delenv("SAKANA_API_KEY", raising=False)
    with pytest.raises(ConfigurationRefusal, match="DIRECT_SAKANA_LIVE_UNSUPPORTED"):
        SakanaOpenRouterAdapter(direct_sakana=True, dry_run=False)


def test_adapter_explicit_key_accepted():
    adapter = SakanaOpenRouterAdapter(api_key="sk-explicit-test-key", dry_run=False)
    assert adapter.api_key == "sk-explicit-test-key"
    with pytest.raises(ProviderError, match="PFP_ACCOUNTED_GATEWAY_REQUIRED"):
        adapter.complete("key alone is insufficient")


def test_adapter_dry_run_completion():
    adapter = SakanaOpenRouterAdapter(dry_run=True)
    content = adapter.complete("Explain the prime hierarchy")
    assert "[DRY-RUN:sakana/fugu-ultra-v2]" in content
    assert len(adapter.call_history) == 1
    assert adapter.total_tokens > 0
    assert adapter.total_cost_usd == 0.0


def test_ask_sakana_convenience_helper():
    res = ask_sakana("Test prompt", dry_run=True)
    assert "[DRY-RUN:sakana/fugu-ultra-v2]" in res


def test_get_backend_sakana_integration():
    backend = get_backend("sakana", dry_run=True)
    assert isinstance(backend, Backend)
    assert backend.complete("hello") is not None


def test_direct_sakana_url_configuration():
    adapter = SakanaOpenRouterAdapter(direct_sakana=True, dry_run=True)
    assert adapter.base_url == SAKANA_DIRECT_BASE_URL
    assert adapter.name == f"direct-sakana:{DEFAULT_SAKANA_MODEL}"


def test_complete_with_receipt_mocked_network(tmp_path):
    gateway, provider = make_gateway(tmp_path, model=DEFAULT_SAKANA_MODEL,
        answer="Verified Fugu response.", max_output_tokens=256)
    adapter = SakanaOpenRouterAdapter(gateway=gateway)
    receipt = adapter.complete_with_receipt("Test question", prefer_openai_sdk=False)
    assert len(provider.calls) == 1
    assert receipt.content == "Verified Fugu response."
    assert receipt.generation_id == f"{DEFAULT_SAKANA_MODEL}-1"
    assert receipt.prompt_tokens == 12 and receipt.completion_tokens == 8
    assert receipt.total_tokens == 20
    assert receipt.cost_usd == 0.000001 and receipt.raw_usage["cost"] == 0.000001
    assert receipt.latency_ms >= 0.0
    assert adapter.total_tokens == 20 and adapter.total_cost_usd == 0.000001


def test_complete_network_http_error(tmp_path):
    gateway, provider = make_gateway(tmp_path, model=DEFAULT_SAKANA_MODEL, max_output_tokens=256)
    calls = []
    def fail(*args, **kwargs):
        calls.append(args)
        raise ProviderError("PROVIDER_HTTP_429")
    provider.complete_result = fail
    adapter = SakanaOpenRouterAdapter(gateway=gateway, max_tokens=256)
    with pytest.raises(ProviderError, match="PROVIDER_HTTP_429"):
        adapter.complete_with_receipt("Should fail on rate limit", prefer_openai_sdk=False)
    assert len(calls) == 1 and adapter.total_cost_usd is None

