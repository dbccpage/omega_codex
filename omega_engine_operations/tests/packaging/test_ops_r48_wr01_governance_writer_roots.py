"""Governance migration checkout boundaries; all writable estates are tmp fixtures."""

from __future__ import annotations

import ast
import importlib.util
import json
import os
import subprocess
import sys
import uuid
from pathlib import Path, PureWindowsPath
from types import SimpleNamespace

import pytest
import yaml

OWNERS = ("reorganize_governance_contracts", "propagate_base_governance_inheritance")


def repo_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "pyproject.toml").is_file() or (parent / ".git").exists():
            return parent
    raise RuntimeError("test source repository marker not found")


def snapshot(root):
    result = {}
    for current, dirs, names in os.walk(root, followlinks=False):
        parent = Path(current)
        dirs[:] = [name for name in dirs if not (parent / name).is_symlink()]
        for name in names:
            path = parent / name
            if not path.is_symlink():
                result[str(path.relative_to(root))] = path.read_bytes()
    return result


def seed(root):
    root.mkdir()
    (root / "pyproject.toml").write_text("[project]\nname='fixture'\nversion='0'\n", encoding="utf-8")
    contracts = root / "omega_engine/moscow/govt/contracts"
    contracts.mkdir(parents=True)
    (contracts / "sample.yaml").write_text("contract_id: urn:omega:sample\nkind: math\n", encoding="utf-8")
    regime = root / "omega_engine_governance" / "_law"
    regime.mkdir()
    (regime / "one.contract.yaml").write_text("contract_id: urn:omega:one\n", encoding="utf-8")
    return root


@pytest.fixture
def estates(tmp_path):
    own = seed(tmp_path / "own")
    sibling = seed(tmp_path / "sibling")
    scripts = own / "scripts"
    scripts.mkdir()
    (scripts / "__init__.py").write_text("", encoding="utf-8")
    for name in (*OWNERS, "reorganize_asi_regime_and_crates"):
        (scripts / f"{name}.py").write_bytes((repo_root() / "scripts" / f"{name}.py").read_bytes())
    package = "wr01_" + uuid.uuid4().hex
    names = [package, *(package + "." + name for name in OWNERS)]
    try:
        spec = importlib.util.spec_from_file_location(package, scripts / "__init__.py", submodule_search_locations=[str(scripts)])
        module = importlib.util.module_from_spec(spec)
        sys.modules[package] = module
        spec.loader.exec_module(module)
        loaded = []
        for name in OWNERS:
            qualified = package + "." + name
            spec = importlib.util.spec_from_file_location(qualified, scripts / f"{name}.py")
            module = importlib.util.module_from_spec(spec)
            sys.modules[qualified] = module
            spec.loader.exec_module(module)
            loaded.append(module)
        yield own, sibling, loaded
    finally:
        # Unique package names cannot replace another consumer's module cache entry.
        for name in tuple(sys.modules):
            if name in names or name.startswith(package + "."):
                del sys.modules[name]


def invoke(modules, owner, **kwargs):
    module = modules[OWNERS.index(owner)]
    function = module.execute_reorganization if owner == OWNERS[0] else module.propagate_inheritance
    return function(**kwargs)


@pytest.mark.parametrize("owner", OWNERS)
def test_default_root_is_not_a_machine_absolute_literal(owner):
    """Original-API source architecture control, collecting without writer imports."""
    tree = ast.parse((repo_root() / "scripts" / f"{owner}.py").read_text(encoding="utf-8"))
    assignments = [node for node in tree.body if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and target.id == "REPO_ROOT" for target in node.targets)]
    literals = [node.value for assignment in assignments for node in ast.walk(assignment.value) if isinstance(node, ast.Constant) and isinstance(node.value, str)]
    assert not any(Path(value).is_absolute() or PureWindowsPath(value).is_absolute() for value in literals)


@pytest.mark.parametrize("owner", OWNERS)
def test_default_call_is_readonly_plan(estates, owner):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    plan = invoke(modules, owner)
    assert plan["status"] == "PLAN_ONLY"
    assert plan["repo_root"] == str(own)
    assert plan["inputs"]
    assert plan["actions"]
    assert all(row["source"] and row["destination"] and row["reason"] for row in plan["actions"])
    assert (snapshot(own), snapshot(sibling)) == before


@pytest.mark.parametrize("owner", OWNERS)
def test_apply_default_changes_only_script_checkout(estates, owner):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    result = invoke(modules, owner, apply=True)
    assert result["status"] in ("PASS", "APPLIED")
    assert snapshot(own) != before[0]
    assert snapshot(sibling) == before[1]


@pytest.mark.parametrize("owner", OWNERS)
def test_explicit_root_apply_changes_only_selected_checkout(estates, owner):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    result = invoke(modules, owner, repo_root=sibling, apply=True)
    assert result["status"] in ("PASS", "APPLIED")
    assert snapshot(own) == before[0]
    assert snapshot(sibling) != before[1]


@pytest.mark.parametrize("owner", OWNERS)
def test_explicit_root_still_defaults_to_readonly(estates, owner):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    plan = invoke(modules, owner, repo_root=sibling)
    assert plan["repo_root"] == str(sibling)
    assert (snapshot(own), snapshot(sibling)) == before


@pytest.mark.parametrize("owner", OWNERS)
def test_markerless_root_refused_before_writes(estates, tmp_path, owner):
    own, sibling, modules = estates
    unrelated = tmp_path / "unrelated"
    unrelated.mkdir()
    before = snapshot(own), snapshot(sibling), snapshot(unrelated)
    with pytest.raises(ValueError, match="marker|needs"):
        invoke(modules, owner, repo_root=unrelated, apply=True)
    assert (snapshot(own), snapshot(sibling), snapshot(unrelated)) == before


@pytest.mark.parametrize("owner", OWNERS)
def test_nonboolean_apply_refused(estates, owner):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    with pytest.raises(TypeError, match="apply must be bool"):
        invoke(modules, owner, apply="yes")
    assert (snapshot(own), snapshot(sibling)) == before


@pytest.mark.parametrize("owner", OWNERS)
@pytest.mark.parametrize("form", ("script", "module"))
def test_cli_default_uses_script_root_from_sibling_cwd(estates, owner, form):
    own, sibling, _modules = estates
    before = snapshot(own), snapshot(sibling)
    argv = [sys.executable, "-E", "-B"]
    argv += [str(own / "scripts" / f"{owner}.py")] if form == "script" else ["-m", f"scripts.{owner}"]
    result = subprocess.run(argv, cwd=sibling if form == "script" else own, capture_output=True, text=True, check=False, timeout=30)
    assert result.returncode == 0, result.stderr
    assert json.loads(result.stdout)["repo_root"] == str(own)
    assert json.loads(result.stdout)["status"] == "PLAN_ONLY"
    assert (snapshot(own), snapshot(sibling)) == before


@pytest.mark.parametrize("owner", OWNERS)
def test_reparse_write_area_refused_before_writes(estates, monkeypatch, owner):
    own, sibling, modules = estates
    target = own / "omega_engine/moscow/govt/_law"
    original = Path.lstat

    def flagged(path, *args, **kwargs):
        info = original(path, *args, **kwargs)
        if path == target:
            return SimpleNamespace(st_mode=info.st_mode, st_file_attributes=0x400)
        return info

    before = snapshot(own), snapshot(sibling)
    monkeypatch.setattr(Path, "lstat", flagged)
    with pytest.raises(ValueError, match="symlink/reparse"):
        invoke(modules, owner, apply=True)
    assert (snapshot(own), snapshot(sibling)) == before


def test_rust_binding_parent_escape_refused(estates):
    own, sibling, modules = estates
    before = snapshot(own), snapshot(sibling)
    with pytest.raises(ValueError, match="parent traversal"):
        modules[0].check_rust_target("../../../sibling", None)
    assert (snapshot(own), snapshot(sibling)) == before


def test_existing_classification_and_slug_routes(estates):
    own, _sibling, modules = estates
    module = modules[0]
    source = own / "omega_engine/moscow/govt/contracts/sample.yaml"
    assert module.normalize_slug("urn:omega:Some contract") == "urn_omega_some_contract"
    assert module.classify_asi_destination(source, {"kind": "math", "contract_id": "quantum"}) == own / "omega_engine/moscow/govt/_law/10_math/quantum"


def test_inheritance_preserves_existing_parent_order_and_base_skip(estates):
    own, sibling, modules = estates
    regime = own / "omega_engine/moscow/govt/_law"
    source = regime / "one.contract.yaml"
    source.write_text("contract_id: urn:omega:one\nrelationships:\n  extends: urn:omega:parent\n", encoding="utf-8")
    base = regime / "base.contract.yaml"
    base.write_text("contract_id: urn:omega:governance:base_contract:v1.0.0\n", encoding="utf-8")
    before_base, before_sibling = base.read_bytes(), snapshot(sibling)
    result = invoke(modules, OWNERS[1], apply=True)
    assert result["updated"] == 1 and result["skipped"] == 1
    assert yaml.safe_load(source.read_text(encoding="utf-8"))["relationships"]["extends"] == ["urn:omega:governance:base_contract:v1.0.0", "urn:omega:parent"]
    assert base.read_bytes() == before_base
    assert snapshot(sibling) == before_sibling


def test_invalid_yaml_archives_only_local_source(estates):
    own, sibling, modules = estates
    source = own / "omega_engine/moscow/govt/contracts/broken.yaml"
    source.write_text("[", encoding="utf-8")
    before_sibling = snapshot(sibling)
    result = invoke(modules, OWNERS[0], apply=True)
    assert result["metrics"]["contracts_archived"] == 1
    assert not source.exists()
    assert (source.parent / "_archive/broken.yaml").read_text(encoding="utf-8") == "["
    assert snapshot(sibling) == before_sibling


def test_twin_is_not_written_for_a_contract_that_needs_no_change(estates):
    own, _sibling, modules = estates
    regime = own / "omega_engine/moscow/govt/_law"
    second = regime / "two.contract.yaml"
    second.write_text("contract_id: urn:omega:two\nrelationships:\n  extends: [urn:omega:governance:base_contract:v1.0.0]\n", encoding="utf-8")
    result = invoke(modules, OWNERS[1], apply=True)
    # "two" already extends the base and has no twin; another contract's update
    # must not cause a twin to be written for it (A-11).
    assert result["updated"] == 1
    assert not (regime / "two_contract.py").exists()


@pytest.mark.parametrize("owner", OWNERS)
def test_concrete_plan_destinations_match_application(estates, owner):
    own, sibling, modules = estates
    before_sibling = snapshot(sibling)
    plan = invoke(modules, owner)
    assert all(len(row["source_sha256"]) == 64 for row in plan["actions"])
    assert {row["operation"] for row in plan["actions"]} == {"write_yaml", "write_twin"}
    invoke(modules, owner, apply=True)
    assert all((own / row["destination"]).is_file() for row in plan["actions"])
    assert snapshot(sibling) == before_sibling


def test_plan_exposes_existing_destination_conflicts_without_writes(estates):
    own, sibling, modules = estates
    destination = own / "omega_engine/moscow/govt/_law/10_math/general/sample.contract.yaml"
    destination.parent.mkdir(parents=True)
    destination.write_text("prior bytes", encoding="utf-8")
    before = snapshot(own), snapshot(sibling)
    plan = invoke(modules, OWNERS[0])
    matches = [row for row in plan["actions"] if row["destination"] == str(destination.relative_to(own))]
    assert len(matches) == 1 and matches[0]["overwrite_conflict"] is True
    assert (snapshot(own), snapshot(sibling)) == before


@pytest.mark.parametrize("apply", (False, True))
def test_directory_at_file_move_destination_refused(estates, apply):
    own, sibling, modules = estates
    source = own / "omega_engine/moscow/govt/contracts/000_broken.yaml"
    source.write_text(
        "contract_id: urn:omega:broken\nkind: rust_file_contract\n", encoding="utf-8"
    )
    destination = source.parent / "_archive/000_broken.yaml"
    destination.mkdir(parents=True)
    sentinel = destination / "keep.txt"
    sentinel.write_text("owned sentinel", encoding="utf-8")
    before = snapshot(own), snapshot(sibling)
    with pytest.raises(ValueError, match="destination must be a regular file or absent"):
        invoke(modules, OWNERS[0], apply=apply)
    assert (snapshot(own), snapshot(sibling)) == before
    assert source.is_file()
    assert destination.is_dir()
    assert sentinel.read_text(encoding="utf-8") == "owned sentinel"
    assert not (destination / source.name).exists()
