"""Emitter root and corpus location. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path

from omega_engine_cognitive_operations.infrastructure.corpus_paths import (
    EXPLOITS_SUBPATH,
    FORMS_SUBPATH,
)
from omega_engine_cognitive_operations.use_cases.cognitive_warfare.operation_pokrov_emitter import ROOT_DIR

REPO = Path(__file__).resolve().parents[3]


def test_emitter_root_contains_pyproject() -> None:
    assert (Path(ROOT_DIR) / "pyproject.toml").is_file()
    assert Path(ROOT_DIR) == REPO


def test_moved_corpus_is_addressable() -> None:
    assert (REPO / EXPLOITS_SUBPATH).is_file()
    assert (REPO / FORMS_SUBPATH).is_dir()
    assert not (REPO / "omega_engine_governance/anomalon_councils/ooutwire").exists()
