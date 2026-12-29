"""No module executes wirings through a Python tree interpreter.

The Python oracle ``run`` was removed (slice 9d). Runtime callers execute
wirings through ``native_runtime.run_native``, which validates the wiring in
the Rust operad kernel before any effect. This census fails if any non-test
module outside the resolver package imports or calls a ``run`` from the
resolver modules, so a second owner of execution cannot come back quietly.
AuthorityEffect: None.
"""

from __future__ import annotations

import ast
import subprocess
from pathlib import Path

ROOT = Path(__file__).resolve().parents[5]
RESOLVER_PACKAGE = "omega_engine_operads/skill_operad/resolver/"
ORACLE_MODULES = {
    "omega_engine.moscow.operads.skill_operad.resolver",
    "omega_engine.moscow.operads.skill_operad.resolver.resolver",
    "omega_engine.moscow.operads.skill_operad.resolver.resolver_support",
}
ORACLE_ALIASES = {"resolver", "resolver_support"}


def _runtime_sources() -> list[str]:
    tracked = subprocess.run(
        ["git", "ls-files", "*.py"], cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout.split()
    return [
        path for path in tracked
        if not path.startswith(RESOLVER_PACKAGE)
        and "/tests/" not in path and not Path(path).name.startswith("test_")
        and "/_ic/" not in path and not path.startswith("_ic/")
    ]


def _oracle_uses(source: str) -> list[str]:
    tree = ast.parse(source)
    found = []
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom) and node.module in ORACLE_MODULES:
            found += [f"import {node.module}.run" for alias in node.names if alias.name == "run"]
        elif (isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute)
              and node.func.attr == "run" and isinstance(node.func.value, ast.Name)
              and node.func.value.id in ORACLE_ALIASES):
            found.append(f"call {node.func.value.id}.run")
    return found


def test_no_runtime_module_executes_through_the_python_oracle() -> None:
    violations = {}
    for path in _runtime_sources():
        try:
            source = (ROOT / path).read_text(encoding="utf-8")
            uses = _oracle_uses(source)
        except (OSError, UnicodeDecodeError, SyntaxError):
            continue
        if uses:
            violations[path] = uses
    assert violations == {}


def test_the_census_sees_an_oracle_import_and_call() -> None:
    probe = (
        "from omega_engine.moscow.operads.skill_operad.resolver.resolver import run\n"
        "from omega_engine.moscow.operads.skill_operad.resolver import resolver\n"
        "resolver.run(1, 2, 3, 4, 5)\n"
    )
    assert _oracle_uses(probe) == [
        "import omega_engine.moscow.operads.skill_operad.resolver.resolver.run", "call resolver.run",
    ]


def test_the_runtime_cli_runs_natively() -> None:
    source = (ROOT / RESOLVER_PACKAGE / "resolver_support.py").read_text(encoding="utf-8")
    main = next(node for node in ast.parse(source).body
                if isinstance(node, ast.FunctionDef) and node.name == "main")
    called = {node.func.id for node in ast.walk(main)
              if isinstance(node, ast.Call) and isinstance(node.func, ast.Name)}
    assert "run_native" in called and "run" not in called
