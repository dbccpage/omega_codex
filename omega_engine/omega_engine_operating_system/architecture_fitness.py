"""Repository-wide OEOS provider-construction fitness rules. AuthorityEffect: None."""

from __future__ import annotations

import ast
from pathlib import Path

_PRODUCTION_ROOT_PREFIXES = ("omega_engine", "api", "src")
_RAW_GATEWAY = "OearsLlmGateway"


class ArchitectureFitnessError(RuntimeError):
    def __init__(self, code: str, message: str) -> None:
        self.code = code
        super().__init__(f"{code}:{message}")


def _builtin_aliases(tree: ast.AST) -> set[str]:
    aliases: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.ImportFrom):
            for alias in node.names:
                if alias.name == _RAW_GATEWAY:
                    aliases.add(alias.asname or alias.name)
    return aliases


def _calls_builtin(tree: ast.AST) -> bool:
    aliases = _builtin_aliases(tree)
    for node in ast.walk(tree):
        if not isinstance(node, ast.Call):
            continue
        function = node.func
        if not isinstance(function, ast.Attribute) or function.attr != "builtin":
            continue
        owner = function.value
        if isinstance(owner, ast.Name) and owner.id in aliases:
            return True
        if isinstance(owner, ast.Attribute) and owner.attr == _RAW_GATEWAY:
            return True
    return False


def direct_builtin_gateway_calls(repo_root: Path) -> tuple[str, ...]:
    """Production modules bypassing OEOS composition via ``.builtin()``."""

    if not isinstance(repo_root, Path) or not repo_root.is_dir():
        raise ArchitectureFitnessError("REPOSITORY_ABSENT", "repository root is absent")
    roots = [
        path
        for path in sorted(repo_root.iterdir())
        if path.is_dir()
        and any(
            path.name == prefix or path.name.startswith(prefix + "_")
            for prefix in _PRODUCTION_ROOT_PREFIXES
        )
    ]
    if not roots:
        raise ArchitectureFitnessError(
            "PRODUCTION_ROOTS_ABSENT", "no governed production roots were found"
        )
    offenders: list[str] = []
    scanned = 0
    for root in roots:
        for path in sorted(root.rglob("*.py")):
            relative_parts = path.relative_to(repo_root).parts
            if "tests" in relative_parts or "test" in relative_parts:
                continue
            scanned += 1
            try:
                tree = ast.parse(path.read_text(encoding="utf-8"))
            except (OSError, SyntaxError) as exc:
                raise ArchitectureFitnessError(
                    "SOURCE_UNREADABLE", str(path.relative_to(repo_root))
                ) from exc
            if _calls_builtin(tree):
                offenders.append(path.relative_to(repo_root).as_posix())
    if scanned == 0:
        raise ArchitectureFitnessError(
            "PRODUCTION_EMPTY", "no production Python modules were scanned"
        )
    return tuple(offenders)


__all__ = [
    "ArchitectureFitnessError",
    "direct_builtin_gateway_calls",
]
