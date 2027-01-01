"""Unit tests for anomalon_kernel.courage.infrastructure.configuration."""

from __future__ import annotations

import os
import sys
from pathlib import Path
from unittest.mock import MagicMock, mock_open, patch

import pytest

from anomalon_kernel.courage.infrastructure.configuration import (
    Paths,
    _load_dotenv,
    load_engine_config,
    resolve_kernel_dir,
    resolve_root,
)


# ---------------------------------------------------------------------------
# resolve_kernel_dir
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_resolve_kernel_dir_exists(tmp_path: Path) -> None:
    """When anomalon_kernel/ exists under root, return it."""
    kernel = tmp_path / "anomalon_kernel"
    kernel.mkdir()
    assert resolve_kernel_dir(tmp_path) == kernel


@pytest.mark.unit
def test_resolve_kernel_dir_fallback(tmp_path: Path) -> None:
    """When anomalon_kernel/ does NOT exist, return root unchanged."""
    assert resolve_kernel_dir(tmp_path) == tmp_path


# ---------------------------------------------------------------------------
# resolve_root
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_resolve_root_returns_path() -> None:
    """resolve_root() must return an absolute Path."""
    result = resolve_root()
    assert isinstance(result, Path)
    assert result.is_absolute()


# ---------------------------------------------------------------------------
# Paths properties
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_paths_prep_area(tmp_paths) -> None:
    p = tmp_paths.prep_area
    assert p.parts[-2:] == (".cognition", "prep_area")


@pytest.mark.unit
def test_paths_normalized_dir(tmp_paths) -> None:
    p = tmp_paths.normalized_dir
    assert p.parts[-2:] == (".cognition", ".external_knowledge_raw_data_source")


@pytest.mark.unit
def test_paths_knowledge_dir(tmp_paths) -> None:
    p = tmp_paths.knowledge_dir
    assert p.parts[-2:] == (".intelligence", ".knowledge")


@pytest.mark.unit
def test_paths_trace_file(tmp_paths) -> None:
    p = tmp_paths.trace_file
    assert p.name == "unified_oe_trace.jsonl"
    assert p.suffix == ".jsonl"
    assert ".knowledge" in p.parts


@pytest.mark.unit
def test_paths_crystallizations_file(tmp_paths) -> None:
    p = tmp_paths.crystallizations_file
    assert p.name == "pontius_pilate_crystallizations.jsonl"
    assert ".knowledge" in p.parts


@pytest.mark.unit
def test_paths_lambda_registry(tmp_paths) -> None:
    p = tmp_paths.lambda_registry
    assert p.name == "lambda_registry.jsonl"
    assert ".hardened_lambdas" in p.parts


@pytest.mark.unit
def test_paths_adjacency_graph(tmp_paths) -> None:
    p = tmp_paths.adjacency_graph
    assert p.name == "lambda_adjacency_graph.json"
    # Must be under omega_core/.codex/lookup
    idx = list(p.parts).index("omega_core")
    tail = p.parts[idx:]
    assert tail == ("omega_core", ".codex", "lookup", "lambda_adjacency_graph.json")


@pytest.mark.unit
def test_paths_rules_registry(tmp_paths) -> None:
    p = tmp_paths.rules_registry
    assert p.name == "rules_registry.md"
    idx = list(p.parts).index("omega_core")
    tail = p.parts[idx:]
    assert tail == ("omega_core", ".rules", "rules_registry.md")


@pytest.mark.unit
def test_paths_target_dirs(tmp_paths) -> None:
    dirs = tmp_paths.target_dirs
    assert isinstance(dirs, list)
    assert len(dirs) == 3
    for d in dirs:
        assert d.name == "debug"


@pytest.mark.unit
def test_paths_stamp_script_found(tmp_root: Path) -> None:
    """When the stamp script exists at scripts/stamp_kernel_headers.py, return it."""
    scripts_dir = tmp_root / "scripts"
    scripts_dir.mkdir()
    script = scripts_dir / "stamp_kernel_headers.py"
    script.write_text("# stamp")
    paths = Paths(tmp_root)
    assert paths.stamp_script is not None
    assert paths.stamp_script.name == "stamp_kernel_headers.py"


@pytest.mark.unit
def test_paths_stamp_script_not_found(tmp_path: Path) -> None:
    """When no stamp script exists in any candidate location, return None."""
    # Use a fresh tmp_path as root. None of the candidate locations
    # (root/scripts, root.parent/scripts, ~/scripts) should have the file.
    # Patch Path.exists on the candidates to guarantee isolation from the
    # real filesystem (e.g. if ~/scripts/stamp_kernel_headers.py exists).
    paths = Paths(tmp_path)
    original_exists = Path.exists

    def fake_exists(self: Path) -> bool:
        if self.name == "stamp_kernel_headers.py":
            return False
        return original_exists(self)

    with patch.object(Path, "exists", fake_exists):
        assert paths.stamp_script is None


@pytest.mark.unit
def test_paths_omega_config_yaml(tmp_paths) -> None:
    p = tmp_paths.omega_config_yaml
    assert p.name == "config.yaml"
    assert "infrastructure" in p.parts


# ---------------------------------------------------------------------------
# _load_dotenv
# ---------------------------------------------------------------------------
#
# _load_dotenv() builds its file list from Path.home() and Path(__file__).
# We cannot redirect those at call-time, so we patch Path.home() to point
# into our tmp directory and let the second candidate fall through to its
# real (non-matching) location.
# ---------------------------------------------------------------------------


def _make_env_file(directory: Path, content: str) -> Path:
    """Write a .env file in *directory* with *content* and return its path."""
    env_file = directory / ".env"
    env_file.write_text(content, encoding="utf-8")
    return env_file


@pytest.mark.unit
def test_load_dotenv_loads_env(tmp_path: Path, monkeypatch) -> None:
    """_load_dotenv sets env vars from a .env file found at Path.home()/.env."""
    _make_env_file(tmp_path, "TEST_CFG_DOTENV_LOAD=hello_world\n")
    monkeypatch.delenv("TEST_CFG_DOTENV_LOAD", raising=False)

    with patch.object(Path, "home", return_value=tmp_path):
        _load_dotenv()

    assert os.environ.get("TEST_CFG_DOTENV_LOAD") == "hello_world"
    monkeypatch.delenv("TEST_CFG_DOTENV_LOAD", raising=False)


@pytest.mark.unit
def test_load_dotenv_no_overwrite(tmp_path: Path, monkeypatch) -> None:
    """_load_dotenv must NOT overwrite a key already present in os.environ."""
    _make_env_file(tmp_path, "TEST_CFG_NOOVERWRITE=replaced\n")
    monkeypatch.setenv("TEST_CFG_NOOVERWRITE", "original")

    with patch.object(Path, "home", return_value=tmp_path):
        _load_dotenv()

    assert os.environ["TEST_CFG_NOOVERWRITE"] == "original"


@pytest.mark.unit
def test_load_dotenv_skips_comments(tmp_path: Path, monkeypatch) -> None:
    """Lines starting with '#' must be ignored by _load_dotenv."""
    content = (
        "# This is a comment\n"
        "TEST_CFG_COMMENT_VAL=loaded\n"
        "# Another comment\n"
    )
    _make_env_file(tmp_path, content)
    monkeypatch.delenv("TEST_CFG_COMMENT_VAL", raising=False)

    with patch.object(Path, "home", return_value=tmp_path):
        _load_dotenv()

    assert os.environ.get("TEST_CFG_COMMENT_VAL") == "loaded"
    # Verify no comment artifact leaked into environ
    for key in os.environ:
        assert not key.startswith("#")

    monkeypatch.delenv("TEST_CFG_COMMENT_VAL", raising=False)


# ---------------------------------------------------------------------------
# load_engine_config
# ---------------------------------------------------------------------------


@pytest.mark.unit
def test_load_engine_config_no_file(tmp_root: Path) -> None:
    """When no YAML config file exists, return an empty dict."""
    # Patch Path.exists to return False for any .yaml file so neither the
    # primary config.yaml nor the fallback omega_engine.yaml is found.
    original_exists = Path.exists

    def fake_exists(self: Path) -> bool:
        if self.suffix in (".yaml", ".yml"):
            return False
        return original_exists(self)

    with patch.object(Path, "exists", fake_exists):
        result = load_engine_config(tmp_root)

    assert result == {}


@pytest.mark.unit
def test_load_engine_config_with_yaml(tmp_root: Path) -> None:
    """When a YAML config file is found and pyyaml is available, return parsed data."""
    expected = {"engine": {"tier": "local"}, "debug": True}

    mock_yaml = MagicMock()
    mock_yaml.safe_load.return_value = expected

    # Make Path.exists return True so the function reaches the yaml import
    original_exists = Path.exists

    def fake_exists(self: Path) -> bool:
        if self.name in ("config.yaml", "omega_engine.yaml"):
            return True
        return original_exists(self)

    with patch.object(Path, "exists", fake_exists), \
         patch("builtins.open", mock_open(read_data="")), \
         patch.dict(sys.modules, {"yaml": mock_yaml}):
        result = load_engine_config(tmp_root)

    assert result == expected
    mock_yaml.safe_load.assert_called_once()


@pytest.mark.unit
def test_load_engine_config_no_yaml(tmp_root: Path) -> None:
    """When pyyaml is not installed, return {} without raising."""
    original_exists = Path.exists

    def fake_exists(self: Path) -> bool:
        if self.name in ("config.yaml", "omega_engine.yaml"):
            return True
        return original_exists(self)

    # Setting sys.modules["yaml"] = None causes `import yaml` to raise
    # ImportError, which the function catches and returns {}.
    with patch.object(Path, "exists", fake_exists), \
         patch("builtins.open", mock_open(read_data="")), \
         patch.dict(sys.modules, {"yaml": None}):
        result = load_engine_config(tmp_root)

    assert result == {}
