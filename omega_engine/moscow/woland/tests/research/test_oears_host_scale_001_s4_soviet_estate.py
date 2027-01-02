"""SCALE-001 S4 — Soviet estate kills for cheap propose surface.

Landau: state invariant → derive failure → kill with real mutation.
AuthorityEffect None. No GlobalGreen. Fixture residual propose OK.
"""

from __future__ import annotations

import importlib

import pytest

pytestmark = pytest.mark.usefixtures("pfp_prose_fixture")

from omega_engine_woland.domain.providers.allowlist import (
    ModelAllowlist,
)
from omega_engine_woland.domain.providers.budget import (
    PriceTable,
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
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.providers.ollama_local import (
    OllamaNotRunning,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    OPENROUTER_API_KEY_ENV,
    resolve_openai_compat_api_key,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    catalog_routes,
    fixture_residual_improver_propose,
    improver_default_route,
    local_improver_route,
    resolve_stage_route,
    run_propose_for_route,
)

# ---------------------------------------------------------------------------
# Invariant: SCALE-001 modules remain importable
# ---------------------------------------------------------------------------

_SCALE_MODULES = (
    "omega_engine_woland.infrastructure.research.stage_routes",
    "omega_engine_woland.infrastructure.providers.ollama_local",
    "omega_engine_woland.infrastructure.providers.openai_compat",
    "omega_engine_woland.domain.providers.allowlist",
    "omega_engine_woland.domain.providers.budget",
    "omega_engine_woland.infrastructure.providers.gateway",
)


def test_scale_001_modules_importable():
    for name in _SCALE_MODULES:
        assert importlib.import_module(name) is not None


# ---------------------------------------------------------------------------
# Invariant: unallowlisted / unpriced never charge budget
# ---------------------------------------------------------------------------


def test_soviet_unallowlisted_openrouter_no_spend_no_transport():
    calls: list[str] = []

    def tracking(provider, model, request):
        calls.append(f"{provider.value}:{model}")
        raise AssertionError("transport must not run")

    gw = OearsLlmGateway.builtin(transport=tracking)
    with pytest.raises(ModelNotAllowed):
        gw.complete(
            CandidateRequest("s", "u"),
            provider=Provider.OPENROUTER,
            model="not-allowlisted-model",
        )
    assert calls == []
    assert gw.policy.budget.spent_microusd == 0


def test_soviet_unpriced_model_refused():
    with pytest.raises(ModelNotAllowed, match="PRICE_OBSERVATION_MISSING"):
        PriceTable.builtin().cost_microusd("totally-unpriced-xyz", 100, 100)


def test_soviet_budget_kill_blocks_overspend():
    """Tiny budget: first admit may succeed or fail; overspend must raise."""
    gw = OearsLlmGateway.builtin(budget_microusd=1, max_output_tokens=1024)
    with pytest.raises(BudgetExceeded):
        # Flash estimate + max_output will exceed 1 microusd worst-case
        gw.complete(
            CandidateRequest("system", "user residual"),
            provider=Provider.OPENROUTER,
            model="deepseek/deepseek-v4-flash",
        )
    assert gw.policy.budget.spent_microusd == 0


# ---------------------------------------------------------------------------
# Invariant: AuthorityEffect None / no GlobalGreen
# ---------------------------------------------------------------------------


def test_soviet_global_green_candidate_refused():
    with pytest.raises(ProviderError, match="GlobalGreen"):
        CandidateResponse(
            content="done",
            model="deepseek/deepseek-v4-flash",
            provider="openrouter",
            claims_global_green=True,
        )


def test_soviet_authority_effect_must_be_none():
    with pytest.raises(ProviderError, match="authority_effect"):
        CandidateResponse(
            content="x",
            model="m",
            provider="fixture",
            authority_effect="Write",
        )


# ---------------------------------------------------------------------------
# Invariant: OPENROUTER_API_KEY empty refuses live resolve
# ---------------------------------------------------------------------------


def test_soviet_openrouter_key_empty_refuses(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.delenv(OPENROUTER_API_KEY_ENV, raising=False)
    with pytest.raises(ProviderConfigError, match=OPENROUTER_API_KEY_ENV):
        resolve_openai_compat_api_key(Provider.OPENROUTER)


# ---------------------------------------------------------------------------
# Invariant: route catalog honest
# ---------------------------------------------------------------------------


def test_soviet_catalog_improver_flash_build_host_only():
    rows = {r["stage_id"]: r for r in catalog_routes()}
    imp = rows["stage_1_improver"]
    assert imp["propose_provider"] == "openrouter"
    assert imp["propose_model"] == "deepseek/deepseek-v4-flash"
    build = rows["stage_5_build_public_object"]
    assert build["propose_provider"] is None
    assert build["tier"] == "host_only"


def test_soviet_host_only_propose_refused():
    gw = OearsLlmGateway.builtin()
    route = resolve_stage_route(stage_id="stage_5_build_public_object")
    with pytest.raises(ProviderConfigError, match="no propose LLM"):
        run_propose_for_route(gw, route, CandidateRequest("s", "u"))


# ---------------------------------------------------------------------------
# Invariant: Ollama live refuse when down
# ---------------------------------------------------------------------------


def test_soviet_local_live_refuse_when_ollama_down():
    def _down(_url: str, _t: float) -> dict:
        raise OSError("connection refused")

    gw = OearsLlmGateway.builtin()
    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(
            gw,
            local_improver_route(),
            CandidateRequest("s", "u"),
            require_local_live=True,
            ollama_get_json=_down,
        )


# ---------------------------------------------------------------------------
# S4 exit: one residual improver propose (fixture OK)
# ---------------------------------------------------------------------------


def test_soviet_fixture_residual_improver_propose():
    out = fixture_residual_improver_propose(
        gateway=OearsLlmGateway.builtin(), residual_id="R-SCALE-001-DEMO"
    )
    assert out["residual_id"] == "R-SCALE-001-DEMO"
    assert out["authority_effect"] == "None"
    assert out["claims_global_green"] is False
    assert out["applied"] is False
    assert out["human_accept_required"] is True
    pr = out["propose_receipt"]
    assert pr["stage_route"]["skill_id"] == "paper-improver"
    assert pr["stage_route"]["propose_model"] == "deepseek/deepseek-v4-flash"
    assert pr["budget"]["cost_microusd"] > 0
    assert pr["candidate"]["authority_effect"] == "None"
    assert out["content_len"] > 0


def test_soviet_flash_price_floor_conservative():
    """Invariant: Flash priced at least conservative list (140k/280k per MTok)."""
    table = PriceTable.builtin()
    assert table.cost_microusd("deepseek/deepseek-v4-flash", 1_000_000, 0) == 140_000
    assert table.cost_microusd("deepseek/deepseek-v4-flash", 0, 1_000_000) == 280_000


def test_soviet_allowlist_has_openrouter_flash():
    ModelAllowlist.builtin().check(Provider.OPENROUTER, "deepseek/deepseek-v4-flash")


def test_soviet_improver_default_route_stable():
    r = improver_default_route()
    assert r.propose_provider == "openrouter"
    assert r.authority_effect == "None"
