"""SCALE-001 S2 — stage→tier route table.

AuthorityEffect: None. Fixture transport only.
"""

from __future__ import annotations

import pytest

pytestmark = pytest.mark.usefixtures("pfp_prose_fixture")

from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    JudgeMode,
    RouteTier,
    catalog_routes,
    improver_default_route,
    resolve_stage_route,
    run_propose_for_route,
)


def test_improver_default_is_openrouter_flash():
    r = improver_default_route()
    assert r.stage_id == "stage_1_improver"
    assert r.skill_id == "paper-improver"
    assert r.tier == RouteTier.PROPOSE_CHEAP
    assert r.propose_provider == Provider.OPENROUTER.value
    assert r.propose_model == "deepseek/deepseek-v4-flash"
    assert r.judge_mode == JudgeMode.HOST
    assert r.authority_effect == "None"
    receipt = r.to_receipt()
    assert receipt["propose_model"] == "deepseek/deepseek-v4-flash"
    assert receipt["claims_global_green"] is False


def test_adversary_and_omc_are_strong_judge():
    adv = resolve_stage_route(stage_id="stage_2_adversary")
    assert adv.tier == RouteTier.JUDGE_STRONG
    assert adv.judge_mode == JudgeMode.STRONG
    assert adv.propose_provider is None
    assert adv.judge_provider == Provider.ANTHROPIC.value

    omc = resolve_stage_route(skill_id="omega-old-man-chatgpt-red-team")
    assert omc.tier == RouteTier.JUDGE_STRONG
    assert omc.judge_model == "claude-sonnet-4-20250514"


def test_paper_build_host_only():
    b = resolve_stage_route(stage_id="stage_5_build_public_object")
    assert b.tier == RouteTier.HOST_ONLY
    assert b.judge_mode == JudgeMode.NONE
    assert b.propose_provider is None
    assert b.judge_provider is None


def test_catalog_covers_all_pipeline_stages():
    rows = catalog_routes()
    assert len(rows) == 7
    ids = {r["stage_id"] for r in rows}
    assert "stage_1_improver" in ids
    assert "stage_omega_omc" in ids
    for r in rows:
        assert r["authority_effect"] == "None"


def test_unknown_skill_refused():
    with pytest.raises(ProviderConfigError, match="no stage route"):
        resolve_stage_route(skill_id="not-a-skill")


def test_run_propose_improver_fixture():
    gw = OearsLlmGateway.builtin()
    route = improver_default_route()
    cand, receipt = run_propose_for_route(gw, route, CandidateRequest("s", "u"))
    assert cand.provider == "openrouter"
    assert cand.model == "deepseek/deepseek-v4-flash"
    assert cand.authority_effect == "None"
    assert receipt["stage_route"]["skill_id"] == "paper-improver"
    assert receipt["budget"]["cost_microusd"] > 0
    assert receipt["authority_effect"] == "None"


def test_run_propose_refuses_host_only_build():
    gw = OearsLlmGateway.builtin()
    route = resolve_stage_route(stage_id="stage_5_build_public_object")
    with pytest.raises(ProviderConfigError, match="no propose LLM"):
        run_propose_for_route(gw, route, CandidateRequest("s", "u"))


def test_env_override_propose_model(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "deepseek/deepseek-v4-flash")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "openrouter")
    r = improver_default_route()
    assert r.propose_model == "deepseek/deepseek-v4-flash"
