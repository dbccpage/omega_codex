"""SCALE-001 S3 — Ollama optional local propose + refuse if not running.

AuthorityEffect: None. No real network in unit tests (injected get_json).
"""

from __future__ import annotations

import pytest

from omega_engine_woland.domain.providers.types import (
    CandidateRequest,
    Provider,
    ProviderConfigError,
)
from omega_engine_woland.infrastructure.providers.gateway import (
    OearsLlmGateway,
)
from omega_engine_woland.infrastructure.providers.ollama_local import (
    DEFAULT_OLLAMA_HOST,
    LOCAL_BASE_URL,
    OllamaNotRunning,
    assert_local_propose_ready,
    local_model_name,
    ollama_host,
    ollama_openai_base_url,
    probe_ollama,
    require_ollama_running,
    use_local_propose_env,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    DEFAULT_OLLAMA_HOST as COMPAT_DEFAULT_OLLAMA_HOST,
)
from omega_engine_woland.infrastructure.providers.openai_compat import (
    default_base_url,
)
from omega_engine_woland.infrastructure.research.stage_routes import (
    improver_default_route,
    local_improver_route,
    run_propose_for_route,
)


def _tags_ok(_url: str, _timeout: float) -> dict:
    return {"models": [{"name": "qwen2.5:0.5b"}, {"name": "llama3.2:latest"}]}


def _tags_empty(_url: str, _timeout: float) -> dict:
    return {"models": []}


def _raise_conn(_url: str, _timeout: float) -> dict:
    raise OSError("connection refused")


def test_probe_ollama_running_true():
    r = probe_ollama(get_json=_tags_ok)
    assert r.running is True
    assert "qwen2.5:0.5b" in r.models
    assert r.authority_effect == "None"
    assert r.to_receipt()["claims_global_green"] is False


def test_probe_ollama_running_false_on_connection_error():
    r = probe_ollama(get_json=_raise_conn)
    assert r.running is False
    assert r.error is not None


def test_require_ollama_refuses_when_down():
    with pytest.raises(OllamaNotRunning, match="not running"):
        require_ollama_running(get_json=_raise_conn)


def test_require_ollama_refuses_missing_model():
    with pytest.raises(OllamaNotRunning, match="not in tags"):
        require_ollama_running(
            require_model="deepseek-coder:33b",
            get_json=_tags_ok,
        )


def test_require_ollama_accepts_when_model_present():
    r = require_ollama_running(
        require_model="qwen2.5:0.5b",
        get_json=_tags_ok,
    )
    assert r.running is True


def test_local_improver_route_provider_local():
    r = local_improver_route()
    assert r.propose_provider == Provider.LOCAL.value
    assert r.propose_model == local_model_name()
    assert r.skill_id == "paper-improver"


def test_use_local_propose_env_switches_default(monkeypatch: pytest.MonkeyPatch):
    monkeypatch.delenv("OEARS_DEFAULT_PROPOSE_PROVIDER", raising=False)
    monkeypatch.setenv("OEARS_USE_LOCAL_PROPOSE", "1")
    assert use_local_propose_env() is True
    r = improver_default_route()
    assert r.propose_provider == "local"
    assert r.propose_model == local_model_name()


def test_run_propose_local_route_is_retired_even_without_probe():
    gw = OearsLlmGateway.builtin()
    route = local_improver_route()
    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(gw, route, CandidateRequest("s", "u"), require_local_live=False)
    assert gw.policy.budget.spent_microusd == 0


def test_run_propose_local_live_refuses_when_down():
    gw = OearsLlmGateway.builtin()
    route = local_improver_route()
    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(
            gw,
            route,
            CandidateRequest("s", "u"),
            require_local_live=True,
            ollama_get_json=_raise_conn,
        )


def test_run_propose_local_route_does_not_probe_or_fall_back():
    gw = OearsLlmGateway.builtin()
    route = local_improver_route()
    def forbidden_probe(*args):
        raise AssertionError("retired Woland route reached an Ollama probe")
    with pytest.raises(ProviderConfigError, match="WOLAND_EXECUTOR_RETIRED"):
        run_propose_for_route(gw, route, CandidateRequest("s", "u"),
            require_local_live=True, ollama_get_json=forbidden_probe)
    assert gw.policy.budget.spent_microusd == 0


def test_probe_and_transport_name_the_same_default_host(
    monkeypatch: pytest.MonkeyPatch,
):
    """Anti-drift: one host literal feeds both the probe and the OpenAI-compat base.

    Fails if either LOCAL_BASE_URL or DEFAULT_OLLAMA_HOST is edited to a
    different host (e.g. localhost vs 127.0.0.1), which is exactly the split
    that let a probe report Ollama down while the transport would have reached it.
    """
    monkeypatch.delenv("OEARS_OLLAMA_HOST", raising=False)
    # IPv4 loopback literal: `ollama serve` binds 127.0.0.1 by default, and
    # `localhost` may resolve to ::1 first. Changing this changes where every
    # local propose goes, so it is pinned rather than left to drift.
    assert DEFAULT_OLLAMA_HOST == "http://127.0.0.1:11434"
    assert DEFAULT_OLLAMA_HOST == COMPAT_DEFAULT_OLLAMA_HOST
    assert LOCAL_BASE_URL == f"{DEFAULT_OLLAMA_HOST}/v1"
    assert ollama_host() == DEFAULT_OLLAMA_HOST
    assert ollama_openai_base_url() == LOCAL_BASE_URL
    assert default_base_url(Provider.LOCAL) == ollama_openai_base_url()


def test_probe_url_is_built_from_the_shared_host(monkeypatch: pytest.MonkeyPatch):
    """The URL that actually goes on the wire carries the shared host."""
    monkeypatch.delenv("OEARS_OLLAMA_HOST", raising=False)
    seen: list[str] = []

    def _capture(url: str, _timeout: float) -> dict:
        seen.append(url)
        return {"models": []}

    r = probe_ollama(get_json=_capture)
    assert r.running is True
    assert seen == [f"{DEFAULT_OLLAMA_HOST}/api/tags"]
    assert seen[0].startswith(LOCAL_BASE_URL[: -len("/v1")])


def test_env_override_moves_probe_and_compat_base_together(
    monkeypatch: pytest.MonkeyPatch,
):
    """OEARS_OLLAMA_HOST still steers both derived values, suffix included once."""
    monkeypatch.setenv("OEARS_OLLAMA_HOST", "http://ollama.internal:9999/")
    assert ollama_host() == "http://ollama.internal:9999"
    assert ollama_openai_base_url() == "http://ollama.internal:9999/v1"
    monkeypatch.setenv("OEARS_OLLAMA_HOST", "http://ollama.internal:9999/v1")
    assert ollama_openai_base_url() == "http://ollama.internal:9999/v1"


@pytest.mark.parametrize(
    "override",
    [
        "http://ollama.internal:9999",
        "http://ollama.internal:9999/",
        "http://ollama.internal:9999/v1",
        "http://ollama.internal:9999/v1/",
    ],
)
def test_the_public_transport_resolver_follows_the_override_too(
    monkeypatch: pytest.MonkeyPatch, override: str
):
    """The check the first anti-drift test could not make.

    Collapsing the two host *literals* left resolution split: this module read
    OEARS_OLLAMA_HOST while `default_base_url(Provider.LOCAL)` returned the
    import-time `LOCAL_BASE_URL`. With the override set the probe went to one
    host and the public transport base named another -- the same divergence the
    shared literal was meant to end, one layer up. The original override test
    asserted only this module's two helpers, so it could not see it.

    Mutation: return `LOCAL_BASE_URL` from `default_base_url` again and every
    parametrisation here fails while the no-override test stays green.
    """
    monkeypatch.setenv("OEARS_OLLAMA_HOST", override)
    assert default_base_url(Provider.LOCAL) == "http://ollama.internal:9999/v1"
    assert default_base_url(Provider.LOCAL) == ollama_openai_base_url()
    assert default_base_url(Provider.LOCAL) != LOCAL_BASE_URL


@pytest.mark.parametrize(
    "override",
    ["http://ollama.internal:9999/v1", "http://ollama.internal:9999/v1/"],
)
def test_an_override_carrying_the_compat_suffix_still_probes_the_native_path(
    monkeypatch: pytest.MonkeyPatch, override: str
):
    """`/v1` in the override must not reach the native probe path.

    The override names a HOST, but an operator who pastes an OpenAI-compat base
    URL into it is making an easy mistake. Unnormalised, `probe_ollama` built
    `{host}/v1/api/tags`, which is not an Ollama endpoint -- so the probe would
    report Ollama down on a host that was up.

    Mutation: drop the suffix strip in `openai_compat.ollama_host` and the
    `/v1/api/tags` assertion below fires.
    """
    monkeypatch.setenv("OEARS_OLLAMA_HOST", override)
    seen: list[str] = []

    def _capture(url: str, _timeout: float) -> dict:
        seen.append(url)
        return {"models": []}

    probe_ollama(get_json=_capture)
    assert seen == ["http://ollama.internal:9999/api/tags"]
    assert "/v1/api/tags" not in seen[0]
    # The compat base keeps exactly one suffix.
    assert ollama_openai_base_url() == "http://ollama.internal:9999/v1"


def test_assert_local_propose_ready_refuses_required_model_when_tags_empty():
    # A reachable server with no installed models cannot execute this request.
    with pytest.raises(OllamaNotRunning, match="not in tags"):
        assert_local_propose_ready(model="qwen2.5:0.5b", get_json=_tags_empty)
