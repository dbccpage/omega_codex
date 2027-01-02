"""SCALE-003 S3 — Gemini provider allowlist + budget + fixture gateway.

AuthorityEffect: None. No live network. No GlobalGreen.
"""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.providers.budget import (
    PriceTable,
)
from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    ModelNotAllowed,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    DEFAULT_GEMINI_MODEL,
    DEFAULT_OPENROUTER_GEMINI_MODEL,
    GEMINI_API_KEY_ENV,
    GEMINI_BASE_URL,
    default_base_url,
    default_model,
    resolve_openai_compat_api_key,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    gemini_openrouter_propose_route,
    gemini_strong_judge_route,
)


def test_gemini_on_allowlist_and_priced():
    gw = OearsLlmGateway.builtin()
    gw.allowlist.check(Provider.GEMINI, DEFAULT_GEMINI_MODEL)
    cost = gw.policy.prices.cost_microusd(DEFAULT_GEMINI_MODEL, 100, 50)
    assert cost > 0
    # OpenRouter Gemini slug also priced + allowlisted
    gw.allowlist.check(Provider.OPENROUTER, DEFAULT_OPENROUTER_GEMINI_MODEL)
    assert (
        PriceTable.builtin().cost_microusd(DEFAULT_OPENROUTER_GEMINI_MODEL, 10, 10) > 0
    )


def test_gemini_unallowlisted_model_refused():
    gw = OearsLlmGateway.builtin()
    with pytest.raises(ModelNotAllowed):
        gw.allowlist.check(Provider.GEMINI, "gemini-ultra-not-listed")


def test_gemini_default_base_url_and_model():
    assert default_model(Provider.GEMINI) == DEFAULT_GEMINI_MODEL
    assert default_base_url(Provider.GEMINI) == GEMINI_BASE_URL


def test_gemini_api_key_env_name():
    import os

    old = os.environ.pop(GEMINI_API_KEY_ENV, None)
    try:
        with pytest.raises(ProviderConfigError, match=GEMINI_API_KEY_ENV):
            resolve_openai_compat_api_key(Provider.GEMINI)
        os.environ[GEMINI_API_KEY_ENV] = "test-key-not-real"
        assert resolve_openai_compat_api_key(Provider.GEMINI) == "test-key-not-real"
    finally:
        if old is None:
            os.environ.pop(GEMINI_API_KEY_ENV, None)
        else:
            os.environ[GEMINI_API_KEY_ENV] = old


def test_fixture_gateway_complete_gemini():
    gw = OearsLlmGateway.builtin()
    cand, receipt = gw.complete(
        CandidateRequest("sys", "user residual"),
        provider=Provider.GEMINI,
        model=DEFAULT_GEMINI_MODEL,
    )
    assert cand.provider == Provider.GEMINI.value
    assert cand.model == DEFAULT_GEMINI_MODEL
    assert cand.authority_effect == "None"
    assert cand.claims_global_green is False
    assert cand.transport == "fixture"
    assert "FIXTURE gemini" in cand.content
    assert receipt.cost_microusd > 0
    assert receipt.authority_effect == "None"


def test_fixture_openrouter_gemini_slug():
    gw = OearsLlmGateway.builtin()
    cand, receipt = gw.complete(
        CandidateRequest("s", "u"),
        provider=Provider.OPENROUTER,
        model=DEFAULT_OPENROUTER_GEMINI_MODEL,
    )
    assert cand.provider == Provider.OPENROUTER.value
    assert cand.model == DEFAULT_OPENROUTER_GEMINI_MODEL
    assert receipt.cost_microusd > 0


def test_gemini_strong_judge_route():
    route = gemini_strong_judge_route()
    assert route.judge_provider == Provider.GEMINI.value
    assert route.judge_model == DEFAULT_GEMINI_MODEL
    assert route.propose_provider is None
    assert route.authority_effect == "None"
    d = route.to_receipt()
    assert d["claims_global_green"] is False


def test_gemini_openrouter_propose_route():
    route = gemini_openrouter_propose_route()
    assert route.propose_provider == Provider.OPENROUTER.value
    assert route.propose_model == DEFAULT_OPENROUTER_GEMINI_MODEL
    assert route.skill_id == "paper-improver"


def test_gemini_budget_kill():
    gw = OearsLlmGateway.builtin(budget_microusd=1, max_output_tokens=1024)
    with pytest.raises(Exception) as ei:
        gw.complete(
            CandidateRequest("system", "user residual for gemini budget"),
            provider=Provider.GEMINI,
            model=DEFAULT_GEMINI_MODEL,
        )
    # BudgetExceeded or similar
    assert "budget" in str(ei.value).lower() or ei.type.__name__ == "BudgetExceeded"
