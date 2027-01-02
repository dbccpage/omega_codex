"""Unit tests for the Pontius Pilate bridge path-resolution helpers."""
from __future__ import annotations

from pathlib import Path

import pytest

from anomalon_kernel.courage.bridges.pilate import _resolve_ascent_root, _resolve_registry


@pytest.mark.unit
def test_resolve_ascent_root():
    result = Path(_resolve_ascent_root())
    assert result.parts[-3:] == ("omega_core", "src", "ascent")


@pytest.mark.unit
def test_resolve_registry():
    result = Path(_resolve_registry())
    assert result.parts[-2:] == (".codex", "master_registry.yaml")
