"""Compose the real native provider budget port for swarm integration tests."""

import pytest

from omega_engine.moscow.symbol_game.ffi import get_default_host
from omega_engine.moscow.woland.domain.providers import ports
from omega_engine.moscow.woland.infrastructure.providers.rust_budget import RustBudgetRuntime


@pytest.fixture(autouse=True)
def native_provider_budget(monkeypatch):
    monkeypatch.setattr(ports, "_runtime", RustBudgetRuntime(get_default_host()))
