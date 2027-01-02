"""Finite resolver/proposal-call bindings, not execution authority.

The provider gateway remains fixture-only here. Passing these checks does not
authenticate caller-built routes or establish execution authority.
"""

from __future__ import annotations

from dataclasses import replace

import pytest

pytestmark = pytest.mark.usefixtures("pfp_prose_fixture")

from omega_engine_woland.domain.providers.types import CandidateRequest, Provider, ProviderConfigError
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.domain.research.stage_spec import (
    CODE_STAGE_PIPELINE,
    RIP_PAPERS_STAGE_PIPELINE,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    JudgeMode,
    RouteTier,
    StageRoute,
    code_rust_propose_default_route,
    gemini_openrouter_propose_route,
    gemini_strong_judge_route,
    improver_default_route,
    local_improver_route,
    resolve_stage_route,
    run_propose_for_route,
)


@pytest.fixture(autouse=True)
def isolated_route_environment(monkeypatch):
    for name in (
        "OEARS_DEFAULT_PROPOSE_PROVIDER",
        "OEARS_DEFAULT_PROPOSE_MODEL",
        "OEARS_DEFAULT_JUDGE_PROVIDER",
        "OEARS_DEFAULT_JUDGE_MODEL",
        "OEARS_USE_LOCAL_PROPOSE",
        "OEARS_LOCAL_MODEL",
    ):
        monkeypatch.delenv(name, raising=False)


@pytest.mark.parametrize(
    "stage",
    (*RIP_PAPERS_STAGE_PIPELINE, *CODE_STAGE_PIPELINE),
    ids=lambda stage: stage.stage_id,
)
def test_matching_explicit_pair_preserves_canonical_stage_route(stage):
    expected = resolve_stage_route(stage_id=stage.stage_id)

    paired = resolve_stage_route(
        stage_id=f" {stage.stage_id}\t",
        skill_id=f" {stage.skill_id}\t",
    )

    assert paired == expected
    assert paired.stage_id == stage.stage_id
    assert paired.skill_id == stage.skill_id
    assert paired.authority_effect == "None"
    assert paired.to_receipt()["claims_global_green"] is False


@pytest.mark.parametrize(
    ("skill_id", "stage_id", "tier"),
    [
        ("paper-improver", "stage_1_improver", RouteTier.PROPOSE_CHEAP),
        ("omega-old-man-chatgpt-red-team", "stage_omega_omc", RouteTier.JUDGE_STRONG),
        (
            "techne-code-rust-code-reviewer",
            "skill:techne-code-rust-code-reviewer",
            RouteTier.JUDGE_STRONG,
        ),
    ],
)
def test_skill_only_retains_catalogue_precedence_and_synthetic_routes(
    skill_id,
    stage_id,
    tier,
):
    route = resolve_stage_route(skill_id=skill_id)
    assert (route.stage_id, route.skill_id, route.tier) == (stage_id, skill_id, tier)


@pytest.mark.parametrize(
    ("stage_id", "skill_id", "reason"),
    [
        ("stage_5_build_public_object", "paper-improver", "stage/skill mismatch"),
        ("stage_0_redteam", "paper-build", "stage/skill mismatch"),
        (
            "code_stage_0_lint",
            "techne-code-rust-principal-developer",
            "stage/skill mismatch",
        ),
        ("code_stage_5_contracts_adversary", "paper-adversary", "stage/skill mismatch"),
        ("stage_unknown", "paper-improver", "unknown stage_id"),
        ("stage_unknown", None, "unknown stage_id"),
        ("", "paper-improver", "stage_id must be nonblank"),
        (" \t", "paper-improver", "stage_id must be nonblank"),
        ("", None, "stage_id must be nonblank"),
        (" \t", None, "stage_id must be nonblank"),
    ],
)
def test_explicit_stage_identity_refuses_before_environment_resolution(
    monkeypatch,
    stage_id,
    skill_id,
    reason,
):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "not-a-provider")
    monkeypatch.setenv("OEARS_DEFAULT_JUDGE_PROVIDER", "not-a-provider")

    with pytest.raises(ProviderConfigError, match=reason):
        resolve_stage_route(stage_id=stage_id, skill_id=skill_id)

    # Positive witnesses for reaching the same real environment parsers.
    with pytest.raises(
        ProviderConfigError, match="invalid OEARS_DEFAULT_PROPOSE_PROVIDER"
    ):
        resolve_stage_route(stage_id="stage_1_improver")
    with pytest.raises(
        ProviderConfigError, match="invalid OEARS_DEFAULT_JUDGE_PROVIDER"
    ):
        resolve_stage_route(stage_id="stage_2_adversary")


def test_build_pair_refusal_prevents_gateway_budget_charge():
    gateway = OearsLlmGateway.builtin()
    request = CandidateRequest("receipt-bound proposal", "keep R-OPEN unresolved")
    assert gateway.policy.budget.spent_microusd == 0

    with pytest.raises(ProviderConfigError, match="stage/skill mismatch"):
        run_propose_for_route(
            gateway,
            resolve_stage_route(
                stage_id="stage_5_build_public_object",
                skill_id="paper-improver",
            ),
            request,
        )

    assert gateway.policy.budget.spent_microusd == 0
    candidate, receipt = run_propose_for_route(
        gateway,
        resolve_stage_route(stage_id="stage_1_improver", skill_id="paper-improver"),
        request,
    )
    assert candidate.provider == "openrouter"
    assert candidate.transport == "fixture"
    assert candidate.content
    assert gateway.policy.budget.spent_microusd == receipt["budget"]["cost_microusd"]
    assert gateway.policy.budget.spent_microusd > 0
    assert receipt["stage_route"]["stage_id"] == "stage_1_improver"
    assert receipt["stage_route"]["skill_id"] == "paper-improver"
    assert receipt["authority_effect"] == "None"


def test_matching_pairs_preserve_operator_model_overrides(monkeypatch):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "openrouter")
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_MODEL", "operator-propose-model")
    monkeypatch.setenv("OEARS_DEFAULT_JUDGE_PROVIDER", "gemini")
    monkeypatch.setenv("OEARS_DEFAULT_JUDGE_MODEL", "operator-judge-model")

    proposed = resolve_stage_route(
        stage_id="code_stage_1_rust_propose",
        skill_id="techne-code-rust-principal-developer",
    )
    judged = resolve_stage_route(
        stage_id="stage_2_adversary",
        skill_id="paper-adversary",
    )

    assert proposed.propose_provider == "openrouter"
    assert proposed.propose_model == "operator-propose-model"
    assert judged.judge_provider == "gemini"
    assert judged.judge_model == "operator-judge-model"
    assert judged.propose_provider is None


def test_local_and_gemini_route_helpers_retain_explicit_overrides(monkeypatch):
    monkeypatch.setenv("OEARS_LOCAL_MODEL", "operator-local-model")

    local = local_improver_route()
    gemini_propose = gemini_openrouter_propose_route()
    gemini_judge = gemini_strong_judge_route()

    assert (local.stage_id, local.skill_id) == ("stage_1_improver", "paper-improver")
    assert (local.propose_provider, local.propose_model) == (
        "local",
        "operator-local-model",
    )
    assert (gemini_propose.stage_id, gemini_propose.skill_id) == (
        "stage_1_improver",
        "paper-improver",
    )
    assert (gemini_propose.propose_provider, gemini_propose.propose_model) == (
        "openrouter",
        "google/gemini-2.5-flash",
    )
    assert (gemini_judge.stage_id, gemini_judge.skill_id) == (
        "stage_2_adversary",
        "paper-adversary",
    )
    assert (gemini_judge.judge_provider, gemini_judge.judge_model) == (
        "gemini",
        "gemini-2.5-flash",
    )
    assert gemini_judge.tier == RouteTier.JUDGE_STRONG
    assert gemini_judge.judge_mode == JudgeMode.STRONG
    assert gemini_judge.propose_provider is None


class _ObservedFixtureGateway(OearsLlmGateway):
    """Count entry to the real fixture gateway; do not fabricate its results."""

    complete_calls = 0

    def complete(self, *args, **kwargs):
        self.complete_calls += 1
        return super().complete(*args, **kwargs)


def _raw_propose_route(**changes):
    route = StageRoute(
        stage_id="stage_1_improver",
        skill_id="paper-improver",
        tier=RouteTier.PROPOSE_CHEAP,
        propose_provider="local",
        propose_model="qwen2.5:0.5b",
        judge_mode=JudgeMode.HOST,
        judge_provider=None,
        judge_model=None,
    )
    return replace(route, **changes)


@pytest.mark.parametrize(
    ("changes", "reason"),
    [
        (
            {
                "stage_id": "stage_5_build_public_object",
                "skill_id": "paper-build",
                "tier": RouteTier.HOST_ONLY,
                "judge_mode": JudgeMode.NONE,
            },
            "no propose LLM slot",
        ),
        (
            {
                "stage_id": "code_stage_3_soviet_inspect",
                "skill_id": "techne-code-soviet-inspector",
                "tier": RouteTier.JUDGE_HOST,
            },
            "no propose LLM slot",
        ),
        (
            {
                "stage_id": "skill:techne-code-rust-code-reviewer",
                "skill_id": "techne-code-rust-code-reviewer",
                "tier": RouteTier.JUDGE_STRONG,
                "judge_mode": JudgeMode.STRONG,
            },
            "no propose LLM slot",
        ),
        ({"stage_id": "stage_5_build_public_object"}, "stage/skill mismatch"),
        ({"stage_id": "unregistered-stage"}, "stage identity is not canonical"),
        ({"stage_id": "skill:paper-improver"}, "stage identity is not canonical"),
        ({"stage_id": "skill:unknown", "skill_id": "unknown"}, "skill is unknown"),
        ({"stage_id": 7}, "identities must be exact strings"),
        ({"skill_id": None}, "identities must be exact strings"),
        (
            {"schema_version": "urn:omega:oears:stage_route:v0"},
            "schema_version is invalid",
        ),
        ({"schema_version": None}, "schema_version is invalid"),
        ({"authority_effect": "Write"}, "authority_effect must be None"),
        ({"authority_effect": None}, "authority_effect must be None"),
        ({"tier": "propose_cheap"}, "must be exact enums"),
        ({"judge_mode": "host"}, "must be exact enums"),
        ({"tier": RouteTier.JUDGE_HOST}, "tier/judge binding mismatch"),
        ({"judge_mode": JudgeMode.STRONG}, "tier/judge binding mismatch"),
        ({"judge_provider": "anthropic"}, "incompatible judge LLM slots"),
        ({"judge_model": "caller-asserted-judge"}, "incompatible judge LLM slots"),
        ({"propose_provider": ""}, "provider/model must be nonempty exact strings"),
        ({"propose_provider": " \t"}, "provider/model must be nonempty exact strings"),
        ({"propose_provider": 7}, "provider/model must be nonempty exact strings"),
        ({"propose_provider": "not-a-provider"}, "provider is invalid"),
        ({"propose_model": ""}, "provider/model must be nonempty exact strings"),
        ({"propose_model": " \t"}, "provider/model must be nonempty exact strings"),
        ({"propose_model": 7}, "provider/model must be nonempty exact strings"),
    ],
)
def test_raw_forged_route_refuses_before_probe_gateway_or_budget(changes, reason):
    route = _raw_propose_route(**changes)
    gateway = _ObservedFixtureGateway.builtin()
    probe_calls = []

    def forbidden_probe(url, timeout):
        probe_calls.append((url, timeout))
        raise AssertionError("invalid route reached an Ollama probe")

    with pytest.raises(ProviderConfigError, match=reason):
        run_propose_for_route(
            gateway,
            route,
            CandidateRequest("s", "u"),
            require_local_live=True,
            ollama_get_json=forbidden_probe,
        )

    assert probe_calls == []
    assert gateway.complete_calls == 0
    assert gateway.policy.budget.spent_microusd == 0


def test_exact_route_type_refuses_before_reading_untrusted_properties():
    class HostileRoute(StageRoute):
        def __getattribute__(self, name):
            raise AssertionError("subclass route properties must not be read")

    hostile = HostileRoute(**vars(_raw_propose_route()))
    gateway = _ObservedFixtureGateway.builtin()
    for raw in (hostile, {"stage_id": "stage_1_improver"}, object()):
        with pytest.raises(ProviderConfigError, match="must be an exact StageRoute"):
            run_propose_for_route(gateway, raw, CandidateRequest("s", "u"))
    assert gateway.complete_calls == 0
    assert gateway.policy.budget.spent_microusd == 0


@pytest.mark.parametrize(
    ("factory", "provider", "stage_id"),
    [
        (improver_default_route, "openrouter", "stage_1_improver"),
        (code_rust_propose_default_route, "openrouter", "code_stage_1_rust_propose"),
        (gemini_openrouter_propose_route, "openrouter", "stage_1_improver"),
        (
            lambda: resolve_stage_route(skill_id="techne-code-soviet-builder"),
            "openrouter",
            "skill:techne-code-soviet-builder",
        ),
    ],
)
def test_valid_routes_and_overrides_reach_real_fixture_gateway(
    monkeypatch,
    factory,
    provider,
    stage_id,
):
    route = factory()
    expected_route = route.to_receipt()
    expected_model = route.propose_model
    gateway = _ObservedFixtureGateway.builtin()
    # Dispatch checks the supplied finite binding, not later environment defaults.
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", "not-a-provider")
    monkeypatch.setenv("OEARS_DEFAULT_JUDGE_PROVIDER", "not-a-provider")

    candidate, receipt = run_propose_for_route(
        gateway, route, CandidateRequest("s", "u")
    )

    assert gateway.complete_calls == 1
    expected_cost = 0 if provider == "local" else receipt["budget"]["cost_microusd"]
    assert gateway.policy.budget.spent_microusd == expected_cost
    assert receipt["budget"]["cost_microusd"] == expected_cost
    if provider != "local":
        assert expected_cost > 0
    assert candidate.content
    assert (candidate.provider, candidate.model, candidate.transport) == (
        provider,
        expected_model,
        "fixture",
    )
    assert receipt["stage_route"] == expected_route
    assert receipt["stage_route"]["stage_id"] == stage_id
    assert receipt["authority_effect"] == "None"


def test_retired_local_route_never_probes_or_sends():
    route = _raw_propose_route()
    expected_route = route.to_receipt()
    expected_model = "qwen2.5:0.5b"
    gateway = _ObservedFixtureGateway.builtin()
    probe_calls = []

    def observed_probe(url, timeout):
        probe_calls.append((url, timeout))
        # Frozen dataclasses can still be changed by deliberately bypassing setattr.
        # The admitted field snapshot, not this caller-owned object, must be used.
        object.__setattr__(route, "stage_id", "stage_5_build_public_object")
        object.__setattr__(route, "propose_model", "unallowlisted-after-probe")
        object.__setattr__(route, "authority_effect", "Write")
        return {"models": [{"name": expected_model}]}

    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(gateway, route, CandidateRequest("s", "u"),
            require_local_live=True, ollama_get_json=observed_probe)
    assert probe_calls == []
    assert gateway.complete_calls == 0
    assert gateway.policy.budget.spent_microusd == 0
    assert route.to_receipt() == expected_route


@pytest.mark.parametrize("provider", [
    provider for provider in Provider if provider not in (Provider.FIXTURE, Provider.OPENROUTER)
])
def test_unsupported_executor_refuses_before_gateway_or_budget(monkeypatch, provider):
    monkeypatch.setenv("OEARS_DEFAULT_PROPOSE_PROVIDER", provider.value)
    route = code_rust_propose_default_route()
    gateway = _ObservedFixtureGateway.builtin()

    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(gateway, route, CandidateRequest("s", "u"))

    assert gateway.complete_calls == 0
    assert gateway.policy.budget.spent_microusd == 0


def test_explicit_fixture_route_preserves_pfp_and_fixture_provenance():
    route = _raw_propose_route(propose_provider="fixture", propose_model="fixture-model")
    gateway = _ObservedFixtureGateway.builtin()

    candidate, receipt = run_propose_for_route(gateway, route, CandidateRequest("s", "u"))

    assert gateway.complete_calls == 1
    assert (candidate.provider, candidate.transport) == ("fixture", "fixture")
    assert receipt["stage_route"] == route.to_receipt()
    assert receipt["pfp"]["schema_valid"] is True
    assert receipt["pfp"]["evidence_grade"] == "UNVERIFIED"
    assert receipt["budget"]["cost_microusd"] == gateway.policy.budget.spent_microusd
