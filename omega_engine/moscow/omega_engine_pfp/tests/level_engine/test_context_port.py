"""Pure context binding, inward imports and finite consumer source custody."""

import ast
import sys
from contextvars import Context
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_pfp.infrastructure.level_engine.host import context as ports


def test_unbound_context_refuses_without_installing_resources():
    with pytest.raises(ports.ContextRefusal) as failure:
        Context().run(ports.current_context)
    assert failure.value.code == "LEVEL_ENGINE_CONTEXT_REQUIRED"


def test_fixture_resource_port_is_returned_exactly():
    fixture = SimpleNamespace(runtime_root=Path("fixture-runtime"))

    def exercise():
        ports.configure_context(fixture)
        assert ports.current_context() is fixture
        assert ports.current_context().runtime_root == Path("fixture-runtime")

    Context().run(exercise)


def test_rebinding_loaded_runtime_still_refuses_but_same_binding_is_allowed(request):
    first, changed = SimpleNamespace(runtime_root=Path("first")), SimpleNamespace(runtime_root=Path("changed"))
    name = "omega_engine_pfp.infrastructure.level_engine.host.research_engine.fixture"
    missing = object()
    previous = sys.modules.get(name, missing)
    sys.modules[name] = object()

    def restore_module():
        if previous is missing:
            sys.modules.pop(name, None)
        else:
            sys.modules[name] = previous

    request.addfinalizer(restore_module)

    def exercise():
        ports.configure_context(first)
        ports.configure_context(first)
        with pytest.raises(ports.ContextRefusal) as failure:
            ports.configure_context(changed)
        assert failure.value.code == "LEVEL_ENGINE_CONTEXT_BOUND"
        assert ports.current_context() is first

    Context().run(exercise)


def test_context_port_has_no_outward_import_or_resource_factory():
    source = Path(ports.__file__).read_text(encoding="utf-8")
    imports = [node.module for node in ast.walk(ast.parse(source)) if isinstance(node, ast.ImportFrom)]
    assert not any("infrastructure" in (module or "").split(".") for module in imports)
    assert "installed_context" not in source and "importlib.resources" not in source


def test_finite_consumer_source_closure_includes_moved_context_bytes():
    from omega_engine_pfp.infrastructure.level_engine.finite_consumer import (
        _checker_sources,
    )

    assert _checker_sources()["domain/level_engine_context.py"] == Path(ports.__file__).read_bytes()


@pytest.mark.parametrize("relative", [
    "bind.py", "bootstrap.py", "dispatch.py", "freeze.py", "gate.py", "inject.py",
    "lean_audit.py", "lean_build.py", "lean_gen.py", "lift_check.py", "preflight_draft.py",
    "reach_ledger_check.py", "reach_replay.py", "vendor.py", "research_engine/components.py",
    "research_engine/hygiene.py", "research_engine/ladder_cert.py", "research_engine/level.py",
    "research_engine/sealed.py", "research_engine/replay.py",
])
def test_resource_consumers_import_context_contract_inward(relative):
    host_prefix = "omega_engine_pfp.infrastructure.level_engine.host"
    source = Path(ports.__file__).parent / relative
    tree = ast.parse(source.read_text(encoding="utf-8"))
    context_names = {"ContextRefusal", "LevelEngineContext", "current_context", "configure_context"}
    offenders = [node.lineno for node in ast.walk(tree) if isinstance(node, ast.ImportFrom)
                 and node.module in (
                     "omega_engine_pfp.infrastructure.tower_research.level_engine.context",
                     "omega_engine_pfp.infrastructure.level_engine.context",
                 )
                 and any(alias.name in context_names for alias in node.names)]
    imported: list[tuple[int, str]] = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Import):
            imported.extend((node.lineno, alias.name) for alias in node.names)
        elif isinstance(node, ast.ImportFrom):
            imported.append((node.lineno, node.module or ""))
    infrastructure = [
        lineno for lineno, module in imported
        if "infrastructure" in module.split(".") and not module.startswith(host_prefix)
    ]
    string_literals = [
        node.lineno
        for node in ast.walk(tree)
        if isinstance(node, ast.Constant)
        and isinstance(node.value, str)
        and ".infrastructure." in node.value
        and host_prefix not in node.value
    ]
    assert offenders == [], f"outward resource contract imports at {relative}:{offenders}"
    assert infrastructure == [], f"infrastructure imports at {relative}:{infrastructure}"
    assert string_literals == [], f"outward infrastructure string constants at {relative}:{string_literals}"


def test_load_spec_delegates_to_context_port(request):
    expected = SimpleNamespace(CHALLENGE_ID="edge_endpoints")
    fixture = SimpleNamespace(
        runtime_root=Path("fixture-runtime"),
        load_payload_spec=lambda cid: expected if cid == "edge_endpoints" else None,
        vendor_import_scope=lambda *paths: None,
    )
    prefix = "omega_engine_pfp.infrastructure.level_engine.host.research_engine"
    before = {k: v for k, v in sys.modules.items() if k == prefix or k.startswith(prefix + ".")}

    def restore():
        for k in [k for k in sys.modules if k == prefix or k.startswith(prefix + ".")]:
            if k not in before:
                sys.modules.pop(k, None)
        sys.modules.update(before)

    request.addfinalizer(restore)

    def exercise():
        ports.configure_context(fixture)
        from omega_engine_pfp.infrastructure.level_engine.host.research_engine.level import load_spec

        assert load_spec("edge_endpoints") is expected

    Context().run(exercise)

