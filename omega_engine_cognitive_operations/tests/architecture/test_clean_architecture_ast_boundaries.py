"""Architecture enforcement for the cognitive-operations context."""

from __future__ import annotations

import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
FORBIDDEN = (
    "omega_engine_cognitive_operations.use_cases",
    "omega_engine_cognitive_operations.infrastructure",
    "omega_engine_cognitive_operations.controllers",
    "omega_engine_cognitive_operations.frontend",
    "omega_engine_governance",
    "yaml",
    "sqlite3",
    "requests",
    "httpx",
    "urllib",
    "fastapi",
    "pydantic",
)


def _imports(path: Path) -> list[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"))
    found: list[str] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            found.extend(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom) and node.module:
            found.append(node.module)
    return found


def test_domain_imports_no_outer_layer() -> None:
    violations: list[tuple[str, str]] = []
    for path in (ROOT / "domain").rglob("*.py"):
        for name in _imports(path):
            for forbidden in FORBIDDEN:
                if name == forbidden or name.startswith(forbidden + "."):
                    violations.append((path.name, name))
    assert violations == []


def test_controllers_do_not_import_infrastructure() -> None:
    violations: list[tuple[str, str]] = []
    for path in (ROOT / "controllers").rglob("*.py"):
        for name in _imports(path):
            if name.startswith("omega_engine_cognitive_operations.infrastructure"):
                violations.append((path.name, name))
    assert violations == []
