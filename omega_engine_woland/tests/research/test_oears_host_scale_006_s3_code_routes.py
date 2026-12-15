"""SCALE-006 S3 — Flash propose + strong techne routes for CODE skills."""

from __future__ import annotations

from omega_engine_woland.domain.providers.types import Provider
from omega_engine_woland.infrastructure.research.stage_routes import (
    RouteTier,
    code_catalog_routes,
    code_rust_propose_default_route,
    code_soviet_inspect_route,
    resolve_stage_route,
)


def test_rust_propose_is_flash_cheap() -> None:
    r = code_rust_propose_default_route()
    assert r.tier == RouteTier.PROPOSE_CHEAP
    assert r.propose_provider == Provider.OPENROUTER.value
    assert r.propose_model == "deepseek/deepseek-v4-flash"
    assert r.authority_effect == "None"


def test_soviet_is_host_judge() -> None:
    r = code_soviet_inspect_route()
    assert r.tier == RouteTier.JUDGE_HOST
    assert r.propose_provider is None
    assert r.judge_mode.value == "host"


def test_contracts_adversary_is_strong() -> None:
    r = resolve_stage_route(stage_id="code_stage_5_contracts_adversary")
    assert r.tier == RouteTier.JUDGE_STRONG
    assert r.judge_provider is not None
    assert r.judge_model is not None


def test_code_reviewer_routes_strong() -> None:
    r = resolve_stage_route(skill_id="techne-code-rust-code-reviewer")
    assert r.tier == RouteTier.JUDGE_STRONG


def test_code_catalog_routes_all_resolve() -> None:
    rows = code_catalog_routes()
    assert len(rows) == 7
    for row in rows:
        assert row["authority_effect"] == "None"
        assert row["claims_global_green"] is False
