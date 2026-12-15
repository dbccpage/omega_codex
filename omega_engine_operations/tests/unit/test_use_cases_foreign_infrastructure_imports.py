"""Operations use cases name no other package's infrastructure; no stray module strings."""

from __future__ import annotations

import ast
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[3]
USE_CASES = ROOT / "omega_engine_operations" / "use_cases"
MODULES = (
    USE_CASES / "verification" / "system_red_team" / "probes.py",
    USE_CASES / "verification" / "system_red_team" / "run_attacks.py",
    USE_CASES / "verification" / "system_red_team" / "attack_cases.py",
)


def _imported_modules(tree: ast.AST):
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                yield node.lineno, alias.name
        elif isinstance(node, ast.ImportFrom) and node.level == 0:
            yield node.lineno, node.module or ""


@pytest.mark.parametrize("path", MODULES, ids=lambda path: path.name)
def test_no_import_of_another_packages_infrastructure(path: Path) -> None:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    offenders = [
        f"{path.name}:{line} {module}"
        for line, module in _imported_modules(tree)
        if module.split(".")[0].startswith("omega_engine_")
        and module.split(".")[0] != "omega_engine_operations"
        and "infrastructure" in module.split(".")
    ]
    assert offenders == []
