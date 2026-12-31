"""Integration tests for anomalon_kernel.courage.infrastructure.configuration.

Exercises ``Paths`` and ``load_engine_config`` against the real project
structure on disk (no mocking).
"""

from __future__ import annotations

import pytest
from pathlib import Path

from anomalon_kernel.courage.infrastructure.configuration import (
    Paths,
    load_engine_config,
    resolve_root,
)


@pytest.mark.integration
class TestConfigIntegration:
    """Tests that verify configuration resolves correctly against the real project."""

    def test_paths_with_real_project_structure(self) -> None:
        """Paths resolves standard directory names from the real project root."""
        root = resolve_root()
        paths = Paths(root)

        # Verify key path components
        assert "prep_area" in str(paths.prep_area)
        assert "lambda_registry.jsonl" in str(paths.lambda_registry)
        assert len(paths.target_dirs) == 3

        # Verify paths are absolute
        assert paths.prep_area.is_absolute()
        assert paths.lambda_registry.is_absolute()
        assert paths.adjacency_graph.is_absolute()

    def test_load_engine_config_real(self) -> None:
        """load_engine_config returns a dict whether or not the YAML file exists."""
        root = resolve_root()
        cfg = load_engine_config(root)

        assert isinstance(cfg, dict)

    def test_resolve_root_returns_absolute_path(self) -> None:
        """resolve_root returns an absolute path."""
        root = resolve_root()

        assert root.is_absolute()
        assert root.is_dir()

    def test_paths_normalized_dir(self) -> None:
        """The normalized_dir property points to the raw-data-source directory."""
        root = resolve_root()
        paths = Paths(root)

        assert ".external_knowledge_raw_data_source" in str(paths.normalized_dir)

    def test_paths_external_knowledge_dir(self) -> None:
        """The external_knowledge_dir property is under the knowledge directory."""
        root = resolve_root()
        paths = Paths(root)

        assert ".external_knowledge" in str(paths.external_knowledge_dir)
        assert str(paths.external_knowledge_dir).startswith(str(paths.knowledge_dir))

    def test_paths_hardened_lambdas_dir(self) -> None:
        """The hardened_lambdas_dir is under the knowledge directory."""
        root = resolve_root()
        paths = Paths(root)

        assert ".hardened_lambdas" in str(paths.hardened_lambdas_dir)
        assert str(paths.hardened_lambdas_dir).startswith(str(paths.knowledge_dir))
