"""Clean Architecture fitness tests for omega_engine_woland.

Enforces:
1. Inward Dependency Rule (domain -> nothing outer; use_cases -> domain only,
   never the composition root, infrastructure, controllers or entrypoints).
2. Domain Value Object immutability (frozen dataclasses).
3. Railway-Oriented Programming (Result return types on the use-case entry points).

Every module under a layer is scanned, sub-packages included, and every import
is resolved to an absolute module name first, so ``from ..runtime import x``
and a function-local import are judged exactly like absolute imports. The old
test globbed one directory level and compared raw import strings, which let
``use_cases/bout_service.py`` import the composition root unnoticed.

AuthorityEffect: None.
"""

from __future__ import annotations

import ast
from dataclasses import is_dataclass
from pathlib import Path

from omega_engine_operations.domain.rop.result import Result
from omega_engine_woland.domain import models as domain_models
from omega_engine_woland.use_cases import bout_service

PACKAGE_ROOT = Path(__file__).resolve().parents[1]
REPO_ROOT = PACKAGE_ROOT.parent
PACKAGE = "omega_engine_woland"

#: Known violations in the OEARS research tree. All 5 legacy violations have been
#: resolved via pure domain protocols in domain/research/protocols.py and injection.
ALLOWLIST: dict[tuple[str, str], str] = {}

FORBIDDEN = {
    "domain": ("use_cases", "controllers", "entrypoints", "runtime", "infrastructure"),
    "use_cases": ("controllers", "entrypoints", "runtime", "infrastructure"),
}


def resolve_imports(path: Path) -> set[str]:
    """Absolute module names imported anywhere in ``path``, relative imports resolved."""
    tree = ast.parse(path.read_text(encoding="utf-8"), filename=str(path))
    package = list(path.relative_to(REPO_ROOT).parent.parts)
    imported: set[str] = set()
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.update(alias.name for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            if node.level:
                base = package[: len(package) - (node.level - 1)]
                if node.module:
                    imported.add(".".join([*base, node.module]))
                else:
                    imported.update(".".join([*base, alias.name]) for alias in node.names)
            elif node.module is not None:
                imported.add(node.module)
    return imported


def _layer_violations(layer: str) -> list[tuple[str, str]]:
    violations: list[tuple[str, str]] = []
    for path in sorted((PACKAGE_ROOT / layer).rglob("*.py")):
        if "__pycache__" in path.parts:
            continue
        relative = path.relative_to(REPO_ROOT).as_posix()
        for module in resolve_imports(path):
            for outer in FORBIDDEN[layer]:
                target = f"{PACKAGE}.{outer}"
                if module == target or module.startswith(target + "."):
                    violations.append((relative, module))
    return violations


def test_resolver_sees_relative_imports_and_sub_packages() -> None:
    """Negative control: the scan must see what the flat, string-matching test missed."""
    runtime = PACKAGE_ROOT / "runtime.py"
    assert f"{PACKAGE}.use_cases.bout_service" in resolve_imports(runtime)
    research_files = list((PACKAGE_ROOT / "use_cases" / "research").rglob("*.py"))
    assert research_files, "sub-packages must be part of the scan"
    probe = PACKAGE_ROOT / "use_cases" / "research" / "multi_job_isolation.py"
    assert f"{PACKAGE}.domain.research.protocols" in resolve_imports(probe)


def test_domain_has_zero_outer_layer_dependencies() -> None:
    violations = [v for v in _layer_violations("domain") if v not in ALLOWLIST]
    assert violations == [], f"domain imports an outer layer: {violations}"


def test_use_cases_do_not_import_outer_layers_or_the_composition_root() -> None:
    violations = [v for v in _layer_violations("use_cases") if v not in ALLOWLIST]
    assert violations == [], f"use cases import an outer layer: {violations}"


def test_every_allowlisted_violation_still_exists() -> None:
    """A fixed violation must leave the allowlist; the list cannot silently grow stale."""
    current = set(_layer_violations("domain")) | set(_layer_violations("use_cases"))
    stale = sorted(set(ALLOWLIST) - current)
    assert stale == [], f"allowlist entries for imports that are gone: {stale}"
    assert all(reason.strip() for reason in ALLOWLIST.values())


def test_the_bout_service_no_longer_imports_the_composition_root() -> None:
    """Counterexample: bout_service did `from ..runtime import build_woland_runtime`."""
    imported = resolve_imports(Path(bout_service.__file__))
    assert f"{PACKAGE}.runtime" not in imported


def test_domain_models_are_immutable_value_objects() -> None:
    for attr_name in ("WolandBoutRequestV1", "WolandBoutOutcomeV1"):
        cls = getattr(domain_models, attr_name)
        assert is_dataclass(cls), f"{attr_name} must be a dataclass"
        assert cls.__dataclass_params__.frozen, f"{attr_name} must be frozen (immutable VO)"


def _returns_result(function) -> bool:
    from typing import get_args, get_origin, get_type_hints

    from omega_engine_operations.domain.rop.result import Err, Ok

    return_type = get_type_hints(function).get("return")
    if return_type is None:
        return False
    origins = {get_origin(arg) or arg for arg in get_args(return_type)}
    return (
        (Ok in origins and Err in origins)
        or get_origin(return_type) is Result
        or return_type is Result
    )


def test_rop_monadic_discipline_on_primary_use_cases() -> None:
    """The service returns Result values instead of raising."""
    assert _returns_result(bout_service.WolandSwarmService.execute_bout)


def test_domain_value_object_exact_type_equality() -> None:
    req1 = domain_models.WolandBoutRequestV1(objective="task A", task_key="key_1")
    req2 = domain_models.WolandBoutRequestV1(objective="task A", task_key="key_1")
    assert req1 == req2
    assert hash(req1) == hash(req2)
    assert len({req1, req2}) == 1

    res1 = domain_models.WolandBoutOutcomeV1(
        receipt_id="r1",
        selected_candidate_id="c1",
        disposition="SELECT",
        consecration_state="PROPOSED",
        terminal_verdict="SELECT",
    )
    res2 = domain_models.WolandBoutOutcomeV1(
        receipt_id="r1",
        selected_candidate_id="c1",
        disposition="SELECT",
        consecration_state="PROPOSED",
        terminal_verdict="SELECT",
    )
    assert res1 == res2
    assert hash(res1) == hash(res2)
    assert len({res1, res2}) == 1

    class FakeRequest:
        objective = "task A"
        task_key = "key_1"
        max_rounds = 4
        fixture_mode = True
        request_external_admission = False
        authority_effect = "None"

    assert req1 != FakeRequest()
    assert req1 != "string"
    assert req1 != 42
