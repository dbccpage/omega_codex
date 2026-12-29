"""Owning generator for explicit implementation-custody paths; run with --check in CI."""

from __future__ import annotations
import argparse
import ast
import importlib.util
import json
from pathlib import Path

from ..domain.implementation_source_digest import SOURCE_POLICY

ROOTS = {
    "antiskill": ("omega_engine.moscow.operads.application.anti_skill.anti_skill_v2",),
    "typed_audit": ("omega_engine.moscow.operads.application.typed_contract_audit",),
    "typed_compiler": ("omega_engine.moscow.operads.infrastructure.typed_contract_compiler",),
    "typed_wire": ("omega_engine.moscow.operads.contracts.typed_capabilities_v1",),
}


def manifest_for(root: Path) -> dict:
    def locate(module):
        path = root.joinpath(*module.split("."))
        for candidate in (path.with_suffix(".py"), path / "__init__.py"):
            if candidate.is_file():
                return candidate
        return None

    def closure(entries):
        pending = list(entries)
        seen = set()
        paths = set()
        while pending:
            module = pending.pop()
            if module in seen or not module.startswith(
                ("omega_engine.moscow.operads.", "omega_engine_operations.domain.rop")
            ):
                continue
            seen.add(module)
            path = locate(module)
            if path is None:
                continue
            paths.add(path.relative_to(root).as_posix())
            # Importing a leaf also executes its package initializers. Bind those
            # bytes without treating unrelated lazy exports as active dependencies.
            for parent in path.parents:
                if parent == root:
                    break
                initializer = parent / "__init__.py"
                if initializer.is_file():
                    paths.add(initializer.relative_to(root).as_posix())
            package = module if path.name == "__init__.py" else module.rpartition(".")[0]
            for node in ast.walk(ast.parse(path.read_text(encoding="utf-8-sig"))):
                if isinstance(node, ast.Import):
                    pending.extend(alias.name for alias in node.names)
                elif isinstance(node, ast.ImportFrom):
                    dependency = (
                        importlib.util.resolve_name("." * node.level + (node.module or ""), package)
                        if node.level
                        else node.module or ""
                    )
                    pending.append(dependency)
                    pending.extend(dependency + "." + alias.name for alias in node.names)
        paths.add("omega_engine/moscow/operads/domain/implementation_source_digest.py")
        return sorted(paths)

    return {
        "schema_version": SOURCE_POLICY,
        "groups": {group: closure(entries) for group, entries in ROOTS.items()},
    }


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[4]
    path = root / "omega_engine_operads/contracts/implementation_sources_v1.json"
    raw = (json.dumps(manifest_for(root), indent=2, sort_keys=True) + "\n").encode("utf-8")
    if args.check:
        return 0 if path.read_bytes() == raw else 1
    path.write_bytes(raw)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
