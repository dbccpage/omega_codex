"""Hermetic `tmp_path` fixtures for validator self-tests (zero repo-root reads)."""

from __future__ import annotations

from pathlib import Path

import pytest

from audit_lib.fixtures_factory import create_synthetic_mini_repo


@pytest.fixture
def mini_repo(tmp_path: Path) -> Path:
    """Create a complete valid synthetic mini-repo inside `tmp_path`."""
    return create_synthetic_mini_repo(tmp_path)
