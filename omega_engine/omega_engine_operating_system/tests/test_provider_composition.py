"""OEOS provider composition and bypass prevention. AuthorityEffect: None."""

from __future__ import annotations

import sys
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.security import (
    WindowsDpapiKeyProtector,
)
from omega_engine_operating_system.architecture_fitness import (
    direct_builtin_gateway_calls,
)
from omega_engine_operating_system.composition import (
    compose_live_provider_gateway,
    compose_live_security,
)
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import (
    PriceTable,
    PricingObservationUnavailable,
)
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider


def test_no_production_module_constructs_a_builtin_gateway() -> None:
    root = Path(__file__).resolve().parents[2]
    assert direct_builtin_gateway_calls(root) == ()


def test_architecture_guard_detects_direct_and_aliased_bypasses(tmp_path: Path) -> None:
    package = tmp_path / "omega_engine_demo"
    package.mkdir()
    (package / "direct.py").write_text(
        "from x import OearsLlmGateway\nOearsLlmGateway.builtin()\n",
        encoding="utf-8",
    )
    (package / "aliased.py").write_text(
        "from x import OearsLlmGateway as Gateway\nGateway.builtin()\n",
        encoding="utf-8",
    )
    (package / "attributed.py").write_text(
        "import x as provider_module\nprovider_module.OearsLlmGateway.builtin()\n",
        encoding="utf-8",
    )
    assert direct_builtin_gateway_calls(tmp_path) == (
        "omega_engine_demo/aliased.py",
        "omega_engine_demo/attributed.py",
        "omega_engine_demo/direct.py",
    )


@pytest.mark.skipif(sys.platform != "win32", reason="live composition is Windows-bound")
def test_stale_live_pricing_refuses_before_transport(tmp_path: Path) -> None:
    checkout = tmp_path / "checkout"
    checkout.mkdir()
    (checkout / ".gitignore").write_text("_intelligence/\n_ic/\n", encoding="utf-8")
    import subprocess

    subprocess.run(
        ["git", "-C", str(checkout), "init", "-b", "main"],
        check=True,
        stdout=subprocess.PIPE,
        stderr=subprocess.PIPE,
    )
    security = compose_live_security(checkout, protector=WindowsDpapiKeyProtector())
    calls: list[str] = []

    def transport(provider, model, request):
        calls.append(model)
        raise AssertionError("stale pricing must refuse before transport")

    boundary = compose_live_provider_gateway(
        security,
        execution_id="stale-price",
        provider=Provider.OPENROUTER,
        model_deployment_id="deepseek/deepseek-v4-flash",
        transport=transport,
        allowlist=ModelAllowlist.builtin(),
        prices=PriceTable.builtin(),
        pricing_clock=lambda: "2028-09-21T02:48:45.000000Z",
    )
    with pytest.raises(PricingObservationUnavailable) as exc_info:
        boundary.gateway.complete(CandidateRequest("system", "user"))
    boundary.trace.abandon()
    assert exc_info.value.code == "PRICE_OBSERVATION_STALE"
    assert calls == []
