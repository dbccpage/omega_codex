"""Executable Clean Architecture AST boundary gate for omega_engine_applications/omega_codex_apps/codex_reader/storage."""

from __future__ import annotations

import ast
from pathlib import Path

STORAGE_ROOT = Path(__file__).resolve().parents[1]
FORBIDDEN_DOMAIN_EXTERNALS = {
    "psycopg",
    "psycopg2",
    "yaml",
    "subprocess",
    "urllib",
    "http",
    "requests",
    "httpx",
    "fastapi",
    "supabase",
    "os",
    "pathlib",
    "tempfile",
    "shutil",
}


def _imported_modules(path: Path) -> set[str]:
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    found: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            for alias in node.names:
                found.add(alias.name)
        elif isinstance(node, ast.ImportFrom):
            found.add(node.module or "")
    return found


def test_storage_domain_has_zero_outward_or_io_imports() -> None:
    domain_dir = STORAGE_ROOT / "domain"
    for py_file in sorted(domain_dir.rglob("*.py")):
        for imp in _imported_modules(py_file):
            top = imp.split(".")[0]
            assert top not in FORBIDDEN_DOMAIN_EXTERNALS, f"{py_file} imports forbidden {imp!r}"
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"
            assert "use_cases" not in imp, f"{py_file} imports use_cases: {imp!r}"


def test_storage_use_cases_never_import_infrastructure_or_entrypoints() -> None:
    uc_dir = STORAGE_ROOT / "use_cases"
    for py_file in sorted(uc_dir.rglob("*.py")):
        for imp in _imported_modules(py_file):
            assert "infrastructure" not in imp, f"{py_file} imports infrastructure: {imp!r}"
            assert "entrypoints" not in imp, f"{py_file} imports entrypoints: {imp!r}"
