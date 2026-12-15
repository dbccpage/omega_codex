"""Pytest fixtures with Windows basetemp isolation."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

import pytest

from apps import codex_papers

# The imported tests resolve the package under its historical Anomalon name.
sys.modules.setdefault("omega_engine_research_papers", codex_papers)

# Composition root for the tests: importing it registers the native paper-rules adapter.
import omega_engine_applications.omega_codex_apps.codex_papers.infrastructure.rules  # noqa: E402, F401
import omega_engine_research_papers.infrastructure.rules  # noqa: E402, F401


@pytest.fixture
def isolated_temp_dir() -> Path:
    """Provides a safe isolated temporary directory for test artifacts."""
    with tempfile.TemporaryDirectory(prefix="oe_papers_test_") as tmp:
        yield Path(tmp)

