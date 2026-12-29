"""Inventory production class definitions without rewriting their implementation."""

from __future__ import annotations

import argparse
import ast
import json
from pathlib import Path

EXCLUDED = {"tests", "receipts", "documentation", "__pycache__"}


def class_inventory(root: Path) -> list[dict]:
    package = root / "omega_engine_operads"
    rows = []
    for path in sorted(package.rglob("*.py")):
        relative = path.relative_to(package)
        if EXCLUDED.intersection(relative.parts):
            continue
        tree = ast.parse(path.read_text(encoding="utf-8-sig"))
        definitions = [node for node in ast.walk(tree) if isinstance(node, ast.ClassDef)]
        if len(definitions) > 1 or any(node not in tree.body for node in definitions):
            raise ValueError(f"One top-level class per file required: {relative}")
        if not definitions:
            continue
        first = relative.parts[0]
        roles = {
            "domain": "domain",
            "application": "application",
            "infrastructure": "adapter",
            "frontend": "interface",
            "controllers": "interface",
            "contracts": "wire_contract",
            "skills": "skill_package",
            "hooks": "adapter",
            "structurebench": "benchmark",
        }
        role = roles.get(first, "compatibility")
        if first == "skill_operad":
            role = roles.get(relative.parts[1], "compatibility")
        rows.append(
            {
                "class": definitions[0].name,
                "module": path.relative_to(root).as_posix(),
                "bounded_context": "omega_engine_operads",
                "architectural_role": role,
                "invariant_ids": ["OEOP-ARCH-01"],
            }
        )
    return rows


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parents[4]
    path = root / "omega_engine_operads/documentation/architecture_class_inventory.json"
    data = json.loads(path.read_bytes())
    expected = class_inventory(root)
    if args.check:
        return 0 if data.get("classes") == expected else 1
    data["schema"] = 2
    data["source_revision"] = "966f64dd3489bf581e0db5f0fb8c4114958c2dfe"
    data["classes"] = expected
    dto_map = {
        "CompileCatalogCommand": ("omega_engine/moscow/operads/application/commands/compile_catalog.py", "omega_engine/moscow/operads/application/commands/compile_catalog_command.py"),
        "VerifyCatalogCommand": ("omega_engine/moscow/operads/application/commands/verify_catalog.py", "omega_engine/moscow/operads/application/commands/verify_catalog_command.py"),
        "CompileProjectionCommand": ("omega_engine/moscow/operads/application/commands/compile_projection.py", "omega_engine/moscow/operads/application/commands/compile_projection_command.py"),
        "CompileLicensedTermCommand": ("omega_engine/moscow/operads/application/commands/compile_licensed_term.py", "omega_engine/moscow/operads/application/commands/compile_licensed_term_command.py"),
        "GetCatalogQuery": ("omega_engine/moscow/operads/application/queries/get_catalog.py", "omega_engine/moscow/operads/application/queries/get_catalog_query.py"),
        "ValidateWorkflowsQuery": ("omega_engine/moscow/operads/application/queries/validate_workflows.py", "omega_engine/moscow/operads/application/queries/validate_workflows_query.py"),
    }
    for row in data["moves"]:
        module = {
            "PlanRefusal": "plan_refusal",
            "WorkflowCompileRefusal": "workflow_compile_refusal",
            "ImmuneEvidenceRefusal": "immune_evidence_refusal",
        }.get(row["class"])
        if module:
            row["new_module"] = f"omega_engine/moscow/operads/domain/{module}.py"
        if row["class"] in dto_map:
            row["old_module"], row["new_module"] = dto_map[row["class"]]
        elif row["old_module"] in (
            "omega_engine/moscow/operads/application/dtos/command_dtos.py",
            "omega_engine/moscow/operads/application/dtos/query_dtos.py",
            "omega_engine/moscow/operads/application/dtos/success_dtos.py",
            "omega_engine/moscow/operads/domain/events/domain_events.py",
            "omega_engine/moscow/operads/domain/events/__init__.py",
        ):
            row["old_module"] = row["new_module"]
    path.write_text(json.dumps(data, indent=2) + "\n", encoding="utf-8", newline="\n")
    print(f"Inventoried {len(expected)} production class definitions")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
