"""Tests for OpenRouter BudgetController, fallback cascade, and key resolution.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any

import pytest

from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
from omega_engine_woland.domain.providers.budget import (
    BudgetController,
)
from omega_engine_woland.domain.providers.types import BudgetExceeded, ProviderError
from omega_engine_woland.infrastructure.providers.adapters.model_backends import (
    DEFAULT_CASCADE_MODELS,
    get_backend,
    resolve_openrouter_api_key,
)


def test_budget_controller_initialization_and_properties() -> None:
    ctrl = BudgetController(limit_microusd=250_000)
    assert ctrl.limit_microusd == 250_000
    assert ctrl.spent_microusd == 0
    assert ctrl.remaining_microusd == 250_000


def test_budget_controller_debit_within_limit() -> None:
    ctrl = BudgetController(limit_microusd=250_000)
    spent = ctrl.debit_microusd(50_000)
    assert spent == 50_000
    assert ctrl.spent_microusd == 50_000
    assert ctrl.remaining_microusd == 200_000


def test_budget_controller_exceeded_raises_hard_stop() -> None:
    ctrl = BudgetController(limit_microusd=250_000)
    ctrl.debit_microusd(200_000)
    with pytest.raises(BudgetExceeded) as exc_info:
        ctrl.debit_microusd(60_000)
    assert exc_info.value.requested == 260_000
    assert exc_info.value.limit == 250_000
    assert ctrl.spent_microusd == 200_000
    assert ctrl.remaining_microusd == 50_000


@pytest.mark.parametrize("spent", [0, 250_000])
def test_openrouter_backend_budget_refuses_before_dispatch(monkeypatch, spent):
    import urllib.request
    calls = []
    monkeypatch.setattr(urllib.request, "urlopen", lambda *a, **k: calls.append(a))
    ctrl = BudgetController(250_000)
    ctrl.debit_microusd(spent)
    backend = get_backend("openrouter", model="unpriced", api_key="synthetic", budget_controller=ctrl)
    with pytest.raises(BudgetExceeded, match="BUDGET_ENFORCEMENT_UNAVAILABLE"):
        backend.complete("query")
    assert calls == []
    assert ctrl.spent_microusd == spent


def test_openrouter_configured_primary_succeeds(tmp_path):
    gateway, provider = make_gateway(tmp_path, model=DEFAULT_CASCADE_MODELS[0],
        answer="ok", max_output_tokens=256)
    backend = get_backend("openrouter", models=DEFAULT_CASCADE_MODELS, gateway=gateway, max_tokens=256)
    assert backend.complete("query") == "ok"
    assert len(provider.calls) == 1


@pytest.mark.parametrize("failure", [RuntimeError("programming error"),
                                    ValueError("terminal policy failure"), KeyboardInterrupt()])
def test_openrouter_never_turns_arbitrary_failure_into_fallback(tmp_path, failure):
    gateway, provider = make_gateway(tmp_path, model=DEFAULT_CASCADE_MODELS[0], max_output_tokens=256)
    calls = []
    def send(request, **kwargs):
        calls.append(request)
        raise failure
    provider.complete_result = send
    backend = get_backend("openrouter", models=DEFAULT_CASCADE_MODELS, gateway=gateway, max_tokens=256)
    with pytest.raises(KeyboardInterrupt if isinstance(failure, KeyboardInterrupt) else ProviderError):
        backend.complete("query")
    assert len(calls) == 1


def test_resolve_openrouter_api_key_from_env(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.setenv("OPENROUTER_API_KEY", "sk-or-env-test-12345")
    key = resolve_openrouter_api_key()
    assert key == "sk-or-env-test-12345"


def test_resolve_openrouter_api_key_does_not_read_files(monkeypatch: pytest.MonkeyPatch) -> None:
    monkeypatch.delenv("OPENROUTER_API_KEY", raising=False)

    def reject_file_access(*args: Any, **kwargs: Any) -> None:
        raise AssertionError("credential discovery must not read any file")

    monkeypatch.setattr("builtins.open", reject_file_access)
    with pytest.raises(KeyError, match="OPENROUTER_API_KEY"):
        resolve_openrouter_api_key()
    assert resolve_openrouter_api_key("explicit-test-key") == "explicit-test-key"


def test_cascading_backend_class():
    backend = get_backend("openrouter_cascade", api_key="synthetic")
    assert backend.cascade_models == DEFAULT_CASCADE_MODELS
    assert backend.model == DEFAULT_CASCADE_MODELS[0]
