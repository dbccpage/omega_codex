"""EPIC-ORT-OEARS-V1 / sprint-ort-oears-v1-s2 — budget, allowlist, providers."""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.providers.allowlist import (
    ModelAllowlist,
)
from omega_engine_woland.domain.providers.budget import (
    BudgetController,
    PriceTable,
    PricingObservationUnavailable,
    estimate_input_tokens,
    fixture_pricing_observation,
)
from omega_engine_woland.domain.providers.types import (
    BudgetExceeded,
    CandidateRequest,
    CandidateResponse,
    ModelNotAllowed,
    Provider,
    ProviderConfigError,
    ProviderError,
)
from omega_engine_woland.infrastructure.providers.anthropic_messages import (
    build_anthropic_body,
    build_anthropic_headers,
    fixture_anthropic_payload,
    parse_anthropic_response,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    GROK_BASE_URL,
    OPENAI_BASE_URL,
    build_openai_compat_body,
    build_openai_compat_headers,
    default_base_url,
    fixture_openai_compat_payload,
    parse_openai_compat_response,
)


def _req(sys: str = "system", user: str = "user task") -> CandidateRequest:
    return CandidateRequest(system=sys, user=user)


def test_unpriced_model_refused_spend_unchanged():
    budget = BudgetController(1_000_000)
    table = PriceTable.builtin()
    with pytest.raises(PricingObservationUnavailable) as exc_info:
        table.cost_microusd("no-such-model", 10, 10)
    assert exc_info.value.code == "PRICE_OBSERVATION_MISSING"
    assert budget.spent_microusd == 0


def test_budget_exceeded_before_charge_commits():
    budget = BudgetController(100)
    table = PriceTable.empty().with_observation(
        fixture_pricing_observation("fixture-model", 1_000_000, 0)
    )
    budget.charge(
        "fixture-model",
        table.quote("fixture-model", 90, 0, at_utc="2000-01-01T00:00:00.000000Z"),
    )
    with pytest.raises(BudgetExceeded) as ei:
        budget.charge(
            "fixture-model",
            table.quote("fixture-model", 20, 0, at_utc="2000-01-01T00:00:00.000000Z"),
        )
    assert ei.value.requested == 110
    assert ei.value.limit == 100
    assert budget.spent_microusd == 90


def test_cost_math_rounds_up():
    table = PriceTable.builtin()
    assert table.cost_microusd("gpt-4o-mini", 1_000_000, 0) == 150_000
    assert table.cost_microusd("gpt-4o-mini", 1, 0) == 1
    assert table.cost_microusd("gpt-4o-mini", 0, 0) == 0


def test_estimate_input_tokens_deterministic():
    r = _req("12345", "1234567")
    assert estimate_input_tokens(r) == estimate_input_tokens(
        CandidateRequest(system="12345", user="1234567")
    )
    assert estimate_input_tokens(CandidateRequest("", "")) == 8


def test_allowlist_refuses_unlisted_model():
    al = ModelAllowlist.builtin()
    with pytest.raises(ModelNotAllowed, match="openai:gpt-4o"):
        al.check(Provider.OPENAI, "gpt-4o")
    al.check(Provider.OPENAI, "gpt-4o-mini")


def test_allowlist_is_per_provider():
    al = ModelAllowlist.builtin()
    al.check(Provider.OPENAI, "gpt-4o-mini")
    with pytest.raises(ModelNotAllowed, match="grok:gpt-4o-mini"):
        al.check(Provider.GROK, "gpt-4o-mini")


def test_anthropic_request_shape():
    body = build_anthropic_body(_req("S", "U"), model="claude-sonnet-4-20250514")
    assert body["model"] == "claude-sonnet-4-20250514"
    assert body["system"] == "S"
    assert body["messages"] == [{"role": "user", "content": "U"}]
    assert body["max_tokens"] >= 1
    headers = build_anthropic_headers(api_key="sk-test")
    assert headers["x-api-key"] == "sk-test"
    assert headers["anthropic-version"]


def test_anthropic_headers_require_key():
    with pytest.raises(ProviderConfigError, match="ANTHROPIC"):
        build_anthropic_headers(api_key="  ")


def test_anthropic_parse_and_refusal():
    raw = fixture_anthropic_payload(_req(), model="claude-sonnet-4-20250514")
    resp = parse_anthropic_response(raw, transport="fixture")
    assert "FIXTURE anthropic" in resp.content
    assert resp.provider == "anthropic"
    assert resp.authority_effect == "None"
    refused = {
        "model": "claude-sonnet-4-20250514",
        "content": [],
        "stop_reason": "refusal",
        "usage": {},
    }
    r2 = parse_anthropic_response(refused)
    assert r2.content == "[PROVIDER_REFUSAL]"


def test_openai_compat_request_shape_and_bases():
    assert default_base_url(Provider.OPENAI) == OPENAI_BASE_URL
    assert default_base_url(Provider.GROK) == GROK_BASE_URL
    body = build_openai_compat_body(_req("sys", "usr"), model="gpt-4o-mini")
    assert body["model"] == "gpt-4o-mini"
    assert body["messages"][0] == {"role": "system", "content": "sys"}
    assert body["messages"][1] == {"role": "user", "content": "usr"}
    headers = build_openai_compat_headers(api_key="k")
    assert headers["Authorization"] == "Bearer k"


def test_grok_fixture_parse():
    raw = fixture_openai_compat_payload(
        _req(), provider=Provider.GROK, model="grok-2-latest"
    )
    resp = parse_openai_compat_response(
        raw, provider=Provider.GROK, fallback_model="grok-2-latest", transport="fixture"
    )
    assert resp.provider == "grok"
    assert "FIXTURE grok" in resp.content
    assert resp.claims_global_green is False


def test_gateway_fixture_complete_charges_budget():
    gw = OearsLlmGateway.builtin(budget_microusd=1_000_000)
    cand, receipt = gw.complete(_req("propose fix", "claim C1"))
    assert cand.provider == "fixture"
    assert cand.authority_effect == "None"
    assert receipt.cost_microusd > 0
    assert receipt.spent_after_microusd == receipt.cost_microusd
    assert receipt.pricing_observation_digest.startswith("sha256:")
    assert gw.policy.budget.spent_microusd == receipt.cost_microusd


def test_gateway_refuses_unallowlisted_without_dispatch():
    calls = []

    def tracking(p, m, r):
        calls.append((p, m))
        return fixture_openai_compat_payload(r, provider=Provider.OPENAI, model=m)

    gw = OearsLlmGateway.builtin(transport=tracking)
    with pytest.raises(ModelNotAllowed):
        gw.complete(_req(), provider=Provider.OPENAI, model="gpt-4o")
    assert calls == []
    assert gw.policy.budget.spent_microusd == 0


def test_gateway_budget_blocks_second_request():
    gw = OearsLlmGateway.builtin(budget_microusd=50, max_output_tokens=1024)
    try:
        gw.complete(_req("a", "b"))
    except BudgetExceeded:
        assert gw.policy.budget.spent_microusd == 0
        return
    with pytest.raises(BudgetExceeded):
        for _ in range(10_000):
            gw.complete(_req("a", "b"))


def test_gateway_anthropic_lane_fixture():
    gw = OearsLlmGateway.builtin()
    cand, receipt = gw.complete(
        _req("edit paper", "improve lead"),
        provider=Provider.ANTHROPIC,
        model="claude-sonnet-4-20250514",
    )
    assert cand.provider == "anthropic"
    assert "FIXTURE anthropic" in cand.content
    assert receipt.model == "claude-sonnet-4-20250514"


def test_gateway_openai_and_grok_lanes():
    gw = OearsLlmGateway.builtin()
    c1, _ = gw.complete(_req(), provider=Provider.OPENAI, model="gpt-4o-mini")
    assert c1.provider == "openai"
    c2, _ = gw.complete(_req(), provider=Provider.GROK, model="grok-2-latest")
    assert c2.provider == "grok"


def test_candidate_global_green_refused():
    with pytest.raises(ProviderError, match="GlobalGreen"):
        CandidateResponse(
            content="x",
            model="m",
            provider="fixture",
            claims_global_green=True,
        )
