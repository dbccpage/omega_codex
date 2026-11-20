"""Pytest fixtures with Windows basetemp isolation."""

from __future__ import annotations

import sys
import tempfile
from pathlib import Path

import pytest

from ops import research_papers

# The imported tests resolve the package under its historical Anomalon name.
sys.modules.setdefault("omega_engine_research_papers", research_papers)

# Composition root for the tests: importing it registers the native paper-rules adapter.
import omega_engine_research_papers.infrastructure.rules  # noqa: F401


@pytest.fixture
def isolated_temp_dir() -> Path:
    """Provides a safe isolated temporary directory for test artifacts."""
    with tempfile.TemporaryDirectory(prefix="oe_papers_test_") as tmp:
        yield Path(tmp)

