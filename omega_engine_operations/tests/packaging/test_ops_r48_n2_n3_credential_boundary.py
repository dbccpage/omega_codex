"""Offline credential boundaries for coordinators and the installed demo route."""

from __future__ import annotations

import ast
import builtins
import importlib.util
import json
import os
import sys
import uuid
import urllib.request
from collections.abc import Mapping
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine.moscow.woland.infrastructure.providers import credential_source

COORDINATORS = ("run_mub6_coordinator", "run_quantum_rsi_coordinator")
DEMO_PATH = "omega_engine/moscow/symbol_game/entrypoints/cli/demo_commands.py"


def source_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "scripts/run_mub6_coordinator.py").is_file():
            return parent
    raise RuntimeError("coordinator sources not found")


def load_module(path):
    name = "credential_boundary_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return name, module


@pytest.fixture(params=COORDINATORS, ids=("mub6", "rsi"))
def coordinator(request):
    name, module = load_module(source_root() / "scripts" / f"{request.param}.py")
    try:
        yield module
    finally:
        del sys.modules[name]


@pytest.fixture
def owned_roots(tmp_path, monkeypatch):
    main, linked = tmp_path / "main", tmp_path / "linked"
    gitdir = main / ".git/worktrees/linked"
    gitdir.mkdir(parents=True)
    linked.mkdir()
    (linked / ".git").write_text("gitdir: ../main/.git/worktrees/linked\n", encoding="utf-8")
    (gitdir / "commondir").write_text("../..\n", encoding="utf-8")
    nested = linked / "nested"
    nested.mkdir()
    monkeypatch.chdir(nested)
    for name in ("ANTHROPIC_API_KEY", "OPENROUTER_API_KEY"):
        monkeypatch.delenv(name, raising=False)
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "off")
    return SimpleNamespace(main=main, linked=linked, nested=nested)


def write_keys(path):
    path.write_text("ANTHROPIC_API_KEY=synthetic-anthropic\nOPENROUTER_API_KEY=synthetic-openrouter\n", encoding="utf-8")


@pytest.fixture
def no_sdk_imports(monkeypatch):
    original = builtins.__import__
    attempts = []

    def guarded(name, *args, **kwargs):
        if name.split(".")[0] in {"anthropic", "openai"}:
            attempts.append(name)
            raise AssertionError("provider SDK import reached an offline refusal control")
        return original(name, *args, **kwargs)

    monkeypatch.setattr(builtins, "__import__", guarded)
    return attempts


def canonical_file_reads_only(monkeypatch):
    owner = Path(credential_source.__file__).resolve()
    text, raw = Path.read_text, Path.read_bytes

    def check(path, caller):
        if path.name in {".env", ".git", "commondir"}:
            assert Path(caller).resolve() == owner, "private credential file discovery reached"

    def guarded_text(path, *args, **kwargs):
        check(path, sys._getframe(1).f_code.co_filename)
        return text(path, *args, **kwargs)

    def guarded_bytes(path, *args, **kwargs):
        check(path, sys._getframe(1).f_code.co_filename)
        return raw(path, *args, **kwargs)

    monkeypatch.setattr(Path, "read_text", guarded_text)
    monkeypatch.setattr(Path, "read_bytes", guarded_bytes)


class ReadOnlyEnvironment(Mapping):
    def __init__(self, source):
        self.source = source

    def __getitem__(self, name):
        return self.source[name]

    def __iter__(self):
        return iter(self.source)

    def __len__(self):
        return len(self.source)

    def get(self, name, default=None):
        return self.source.get(name, default)


def test_coordinator_discovery_off_ignores_current_env(coordinator, owned_roots):
    write_keys(owned_roots.nested / ".env")
    with pytest.raises(ValueError, match="^CREDENTIAL_MISSING:"):
        coordinator.load_env()


def test_coordinator_unrelated_parent_is_ignored(coordinator, owned_roots, monkeypatch):
    write_keys(owned_roots.linked.parent / ".env")
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "on")
    with pytest.raises(ValueError, match="^CREDENTIAL_MISSING:"):
        coordinator.load_env()


def test_coordinator_explicit_file_precedes_ambient_key(coordinator, owned_roots, monkeypatch):
    selected = owned_roots.linked / "selected.env"
    selected.write_text("ANTHROPIC_API_KEY=synthetic-explicit\nSIBLING=synthetic-unused\n", encoding="utf-8")
    monkeypatch.setenv("ANTHROPIC_API_KEY", "synthetic-ambient")
    resolved = coordinator.load_env(selected)
    assert resolved == {"ANTHROPIC_API_KEY": "synthetic-explicit"}
    assert coordinator.read_api_key(resolved) == "synthetic-explicit"
    assert os.environ.get("ANTHROPIC_API_KEY") == "synthetic-ambient"


def test_coordinator_resolution_never_writes_environment(coordinator, owned_roots, monkeypatch):
    monkeypatch.setenv("ANTHROPIC_API_KEY", "synthetic-ambient")
    with monkeypatch.context() as guarded:
        guarded.setattr(os, "environ", ReadOnlyEnvironment(os.environ))
        resolved = coordinator.load_env()
        assert coordinator.read_api_key(resolved) == "synthetic-ambient"
    assert os.environ.get("ANTHROPIC_API_KEY") == "synthetic-ambient"


def test_coordinator_main_refuses_before_sdk_import(coordinator, owned_roots, monkeypatch, no_sdk_imports, capsys):
    if "mub6" in Path(coordinator.__file__).name:
        prompt = owned_roots.linked / "prompt.md"
        prompt.write_text("Synthetic prompt.", encoding="utf-8")
        monkeypatch.setattr(coordinator, "locate_prompt", lambda root: prompt)
        monkeypatch.setattr(coordinator, "_load_required", lambda *args: "Synthetic prior answer.")
        argv = ["coordinator", "--continue-from", str(prompt)]
    else:
        argv = ["coordinator", "--round", "1"]
    monkeypatch.setattr(sys, "argv", argv)
    with pytest.raises(SystemExit) as stopped:
        coordinator.main()
    assert stopped.value.code == 1
    assert "CREDENTIAL_MISSING:" in capsys.readouterr().err
    assert not no_sdk_imports


def test_coordinator_main_checkout_fallback_is_canonical(coordinator, owned_roots, monkeypatch):
    write_keys(owned_roots.main / ".env")
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "on")
    canonical_file_reads_only(monkeypatch)
    original = credential_source.resolve_credential
    calls = []

    def resolve(*args, **kwargs):
        calls.append((args, kwargs))
        return original(*args, **kwargs)

    monkeypatch.setattr(credential_source, "resolve_credential", resolve)
    # Coordinators anchor discovery at an explicit checkout, never the process cwd.
    resolved = coordinator.load_env(start=owned_roots.nested)
    assert coordinator.read_api_key(resolved) == "synthetic-anthropic"
    assert len(calls) == 1
    assert "ANTHROPIC_API_KEY" not in os.environ


class RecordingTransport:
    """Sees the key the real factory resolved. Dispatch is not a provider call."""

    provenance = "credential-boundary-fake"

    def __init__(self):
        self.seen = None

    def observe_key(self, value):
        self.seen = value


@pytest.fixture
def demo(owned_roots, monkeypatch):
    """cmd_run calls the real execution.run; only the transport is fake."""
    from omega_engine.moscow.symbol_game.infrastructure.demos import execution as execution_module
    from omega_engine.moscow.symbol_game.infrastructure.estimated_gateway import create_accounted_openrouter_gateway
    import omega_engine.moscow.symbol_game.infrastructure.estimated_gateway as estimated_gateway

    name, module = load_module(source_root() / DEMO_PATH)
    transport = RecordingTransport()
    calls = []

    def factory(*args, **kwargs):
        calls.append({"args": args, "kwargs": dict(kwargs)})
        kwargs["transport"] = transport
        return create_accounted_openrouter_gateway(*args, **kwargs)

    def refuse_socket(*args, **kwargs):
        raise AssertionError("provider socket is not part of the credential boundary test")

    def local_pricing(*args, **kwargs):
        return {"catalog_sha256": "fixture", "row": {"id": "openai/gpt-4o-mini",
            "pricing": {"prompt": "0.000000001", "completion": "0.000000001"}}}

    def named_without_provider(scenario_id, fixture, proposals, quarantine, *, live=False):
        proposals.transcript.append({"response": "synthetic-boundary-bytes"})
        return {"status": "CHECKED"}

    monkeypatch.setattr(estimated_gateway, "create_accounted_openrouter_gateway", factory)
    monkeypatch.setattr(estimated_gateway, "snapshot_pricing", local_pricing)
    monkeypatch.setattr(execution_module, "run_named", named_without_provider)
    monkeypatch.setattr(urllib.request, "urlopen", refuse_socket)
    # Estimated mode stays in-process. The hard budget asks the native host for a liability cap.
    args = SimpleNamespace(scenario_id="demo_eis_failure_classes", output_dir=owned_roots.linked / "output", live=True,
                           model="openai/gpt-4o-mini", max_output_tokens=16, max_provider_calls=1,
                           max_cost_microusd=None, max_estimated_cost_microusd=4000, env_file=None)
    try:
        yield SimpleNamespace(module=module, args=args, calls=calls, transport=transport, execution=execution_module)
    finally:
        del sys.modules[name]


def _receipt(demo):
    return json.loads((demo.args.output_dir / "receipt.json").read_text(encoding="utf-8"))


def test_demo_discovery_off_ignores_checkout_env(demo, owned_roots, no_sdk_imports):
    from omega_engine.moscow.symbol_game.infrastructure.demos.execution import run

    write_keys(owned_roots.linked / ".env")
    assert run is demo.execution.run
    assert sys.modules["omega_engine.moscow.symbol_game.infrastructure.demos.execution"].run is run
    assert demo.module.cmd_run(demo.args) == 1
    receipt = _receipt(demo)
    assert receipt["result"]["status"] == "TYPED_REFUSAL"
    assert receipt["result"]["code"] == "ProviderConfigError"
    assert receipt["result"]["detail"] == "OPENROUTER_KEY_MISSING"
    assert demo.calls and demo.calls[0]["kwargs"].get("env_file") is None
    assert demo.transport.seen is None
    assert "synthetic-openrouter" not in (demo.args.output_dir / "receipt.json").read_text(encoding="utf-8")
    assert "OPENROUTER_API_KEY" not in os.environ
    assert not no_sdk_imports


def test_demo_preserves_ambient_key_without_env_file(demo, monkeypatch, no_sdk_imports):
    monkeypatch.setenv("OPENROUTER_API_KEY", "synthetic-ambient")
    assert demo.module.cmd_run(demo.args) == 0
    assert demo.transport.seen == "synthetic-ambient"
    assert demo.calls[0]["kwargs"].get("env_file") is None
    assert os.environ.get("OPENROUTER_API_KEY") == "synthetic-ambient"
    assert not no_sdk_imports


def test_demo_resolution_never_writes_environment(demo, monkeypatch, no_sdk_imports):
    monkeypatch.setenv("OPENROUTER_API_KEY", "synthetic-ambient")
    with monkeypatch.context() as guarded:
        guarded.setattr(os, "environ", ReadOnlyEnvironment(os.environ))
        assert demo.module.cmd_run(demo.args) == 0
    assert demo.transport.seen == "synthetic-ambient"
    assert not no_sdk_imports


def test_demo_main_checkout_fallback_is_canonical(demo, owned_roots, monkeypatch, no_sdk_imports):
    write_keys(owned_roots.main / ".env")
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "on")
    canonical_file_reads_only(monkeypatch)
    assert demo.module.cmd_run(demo.args) == 0
    assert demo.transport.seen == "synthetic-openrouter"
    assert "OPENROUTER_API_KEY" not in os.environ
    assert not no_sdk_imports


def test_demo_passes_explicit_file_to_execution(demo, owned_roots, monkeypatch, no_sdk_imports):
    (owned_roots.linked / ".env").write_text("OPENROUTER_API_KEY=checkout-secret\n", encoding="utf-8")
    selected = owned_roots.linked / "selected.env"
    selected.write_text("OPENROUTER_API_KEY=explicit-secret\n", encoding="utf-8")
    monkeypatch.setenv("OMEGA_CREDENTIAL_DISCOVERY", "on")
    demo.args.env_file = selected
    assert demo.module.cmd_run(demo.args) == 0
    assert demo.calls[0]["kwargs"]["env_file"] == selected
    assert demo.transport.seen == "explicit-secret"
    assert "OPENROUTER_API_KEY" not in os.environ
    assert "checkout-secret" not in (demo.args.output_dir / "receipt.json").read_text(encoding="utf-8")
    assert not no_sdk_imports


@pytest.mark.parametrize("relative", (*("scripts/" + name + ".py" for name in COORDINATORS), DEMO_PATH), ids=("mub6", "rsi", "demo"))
def test_owned_routes_have_no_private_parser_or_environment_writes(relative):
    tree = ast.parse((source_root() / relative).read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        assert not (isinstance(node, ast.Constant) and node.value == ".env"), "private env-file path remains"
        if isinstance(node, ast.Assign):
            assert not any(isinstance(target, ast.Subscript) and ast.unparse(target.value) == "os.environ" for target in node.targets)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute):
            assert not (ast.unparse(node.func.value) == "os.environ" and node.func.attr in {"pop", "update", "setdefault", "__setitem__"})
