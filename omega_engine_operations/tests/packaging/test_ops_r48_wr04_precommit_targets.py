"""Hook target/filter custody; parse config and source paths without running hooks."""

from __future__ import annotations

import re
import shlex
from pathlib import Path

import pytest
import yaml

SYMBOL_CHECKER = ".agents/skills/governance-pfp/scripts/check_symbol_game.py"
HOOK_IDS = ("check-symbol-game",)


@pytest.fixture(scope="module")
def checkout():
    for parent in Path(__file__).resolve().parents:
        if (parent / ".pre-commit-config.yaml").is_file() and (parent / "pyproject.toml").is_file():
            return parent
    raise RuntimeError("hook configuration checkout not found")


@pytest.fixture(scope="module")
def hooks(checkout):
    config = yaml.safe_load((checkout / ".pre-commit-config.yaml").read_text(encoding="utf-8"))
    return {hook["id"]: hook for repo in config["repos"] if repo["repo"] == "local" for hook in repo["hooks"]}


def test_symbol_game_hook_uses_current_owner(hooks):
    assert shlex.split(hooks[HOOK_IDS[0]]["entry"]) == ["py", "-3.12", SYMBOL_CHECKER]
    assert hooks[HOOK_IDS[0]]["pass_filenames"] is False
    assert hooks[HOOK_IDS[0]]["language"] == "system"


@pytest.mark.parametrize("path", (SYMBOL_CHECKER,))
def test_named_hook_command_targets_are_files(checkout, path):
    assert (checkout / path).is_file(), path


@pytest.mark.parametrize("hook_id,path", (
    (HOOK_IDS[0], SYMBOL_CHECKER),
    (HOOK_IDS[0], ".agents/skills/governance-pfp/scripts/check_pfp.py"),
    (HOOK_IDS[0], ".codex/skills/governance-pfp/scripts/check_symbol_game.py"),
    (HOOK_IDS[0], ".pre-commit-config.yaml"),
))
def test_current_docs_and_owners_trigger_hook(checkout, hooks, hook_id, path):
    assert (checkout / path).is_file(), path
    assert re.search(hooks[hook_id]["files"], path) is not None, (hook_id, path)


@pytest.mark.parametrize("hook_id", HOOK_IDS)
@pytest.mark.parametrize("path", (
    "scratch/retired/lesson.md",
    "omega_engine/moscow/woland/domain/providers/ports.py",
    "omega_engine_education/documentation/2_genesis/levels/old.md",
    "omega_engine_education/documentation/4_genesis_ongoing/README.md",
))
def test_unrelated_and_retired_paths_do_not_trigger_hook(hooks, hook_id, path):
    assert re.search(hooks[hook_id]["files"], path) is None, (hook_id, path)
