"""Source-pinned baseline custody checks. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path

import pytest

from omega_engine_pfp.infrastructure.pilot_baseline import build_baseline

ROOT = next(p for p in Path(__file__).resolve().parents if (p / ".git").exists())


@pytest.mark.parametrize("base", ["main", "df84a59", "../HEAD"])
def test_baseline_refuses_unpinned_source(base):
    with pytest.raises(ValueError, match="FULL_COMMIT_SHA"):
        build_baseline(ROOT, base)
