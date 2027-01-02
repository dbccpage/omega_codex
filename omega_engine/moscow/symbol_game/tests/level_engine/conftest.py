"""Explicit resource context for the relocated research tests."""
import ast
import os
import subprocess
import tempfile
from pathlib import Path

import pytest

from omega_engine_pfp.infrastructure.level_engine.host.context import (
    configure_context,
)
from omega_engine_pfp.infrastructure.level_engine.context import installed_context

_PINNED_19L57G1_COMMIT = "b368f28c39ec85798ddc5c1bb2dfe3106770bc72"


def _path(name: str) -> Path | None:
    value = os.environ.get(name)
    return Path(value) if value else None


def _resolve_vendor(repo_root: Path) -> Path | None:
    explicit = _path("LEVEL_ENGINE_VENDOR")
    if explicit is not None:
        return explicit
    sibling = repo_root.parent / "19L57G1"
    if not (sibling / ".git").exists():
        return None
    worktree = Path(tempfile.gettempdir()) / "omega_level_engine_vendor_b368f28c"
    head = subprocess.run(
        ["git", "-C", str(worktree), "rev-parse", "HEAD"],
        capture_output=True,
        text=True,
        check=False,
    )
    if head.returncode != 0 or head.stdout.strip() != _PINNED_19L57G1_COMMIT:
        subprocess.run(
            [
                "git",
                "-C",
                str(sibling),
                "-c",
                "core.autocrlf=false",
                "worktree",
                "add",
                "--detach",
                "--force",
                str(worktree),
                _PINNED_19L57G1_COMMIT,
            ],
            capture_output=True,
            text=True,
            check=False,
        )
    if (worktree / ".git").exists():
        sample = worktree / "code" / "ci" / "check_prose_watchlist.py"
        status = subprocess.run(
            ["git", "-C", str(worktree), "status", "--porcelain", "--untracked-files=no"],
            capture_output=True,
            text=True,
            check=False,
        )
        if (sample.is_file() and b"\r\n" in sample.read_bytes()) or status.stdout.strip():
            subprocess.run(
                ["git", "-C", str(worktree), "config", "core.autocrlf", "false"],
                capture_output=True,
                text=True,
                check=False,
            )
            subprocess.run(
                ["git", "-C", str(worktree), "-c", "core.autocrlf=false", "rm", "--cached", "-r", "."],
                capture_output=True,
                text=True,
                check=False,
            )
            subprocess.run(
                ["git", "-C", str(worktree), "-c", "core.autocrlf=false", "reset", "--hard", _PINNED_19L57G1_COMMIT],
                capture_output=True,
                text=True,
                check=False,
            )
        return worktree
    return None


explicit_workspace = _path("LEVEL_ENGINE_WORKSPACE")
repository = explicit_workspace or Path(__file__).resolve().parents[3]
configure_context(installed_context(
    repository_root=repository,
    vendor_root=_resolve_vendor(repository),
    output_root=_path("LEVEL_ENGINE_OUTPUT"),
    lean_root=_path("LEVEL_ENGINE_LEAN_ROOT") or (repository / "lean4/research_programs/level_engine"),
))
from omega_engine_pfp.infrastructure.level_engine.host.ports import bind_vendor_import_scope  # noqa: E402

bind_vendor_import_scope()


class _CheckerScriptSyntaxItem(pytest.Item):
    def __init__(self, *, module_path: Path, **kwargs) -> None:
        super().__init__(**kwargs)
        self.module_path = module_path

    def runtest(self) -> None:
        from omega_engine_pfp.infrastructure.level_engine.host.research_engine.preflight import run_checker

        ast.parse(self.module_path.read_bytes(), filename=str(self.module_path))
        assert run_checker(self.module_path, {})[0] in ("ACCEPT", "REFUSE", "ERROR")


class _CheckerScriptModule(pytest.Module):
    def collect(self):
        yield _CheckerScriptSyntaxItem.from_parent(
            self, name="test_checker_script_syntax", module_path=self.path
        )


def pytest_pycollect_makemodule(module_path: Path, parent):
    if module_path.parent.name == "checkers":
        return _CheckerScriptModule.from_parent(parent, path=module_path)
    return None

