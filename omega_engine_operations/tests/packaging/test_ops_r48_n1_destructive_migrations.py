"""Migration boundaries on synthetic estates; deletion is always intercepted."""

from __future__ import annotations

import ast
import importlib.util
import inspect
import json
import os
import shutil
import subprocess
import sys
import uuid
from pathlib import Path, PureWindowsPath
from types import SimpleNamespace

import pytest

OWNERS = (
    "reorganize_asi_regime_and_crates",
    "generate_all_crates_contracts_asi_regime",
    "migrate_prompts_providers_system_to_asi_regime",
)
OWNER_IDS = ("regime", "crates", "packets")


def source_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "scripts" / f"{OWNERS[0]}.py").is_file():
            return parent
    raise RuntimeError("migration sources not found")


def snapshot(root):
    return {
        str(path.relative_to(root)): path.read_bytes()
        for current, _dirs, names in os.walk(root, followlinks=False)
        for name in names
        if not (path := Path(current) / name).is_symlink()
    }


def seed(root):
    root.mkdir()
    (root / "pyproject.toml").write_text("[project]\nname='fixture'\nversion='0'\n", encoding="utf-8")
    contracts = root / "omega_engine/moscow/govt/contracts"
    archive = contracts / "_archive/nested"
    archive.mkdir(parents=True)
    (archive / "history.txt").write_text("retained fixture", encoding="utf-8")
    prompts = contracts / "contracts_prompts"
    prompts.mkdir()
    (prompts / "message.contract.yaml").write_text("contract_id: urn:fixture:message\n", encoding="utf-8")
    source = root / "omega_engine/crates_rs/fixture/src"
    source.mkdir(parents=True)
    (source / "lib.rs").write_text("//! Fixture source.\npub struct Witness;\n", encoding="utf-8")
    return root


@pytest.fixture
def estates(tmp_path, monkeypatch):
    own, sibling = seed(tmp_path / "own"), seed(tmp_path / "sibling")
    scripts = own / "scripts"
    scripts.mkdir()
    (scripts / "__init__.py").write_text("", encoding="utf-8")
    for owner in OWNERS:
        (scripts / f"{owner}.py").write_bytes((source_root() / "scripts" / f"{owner}.py").read_bytes())
    package = "migration_fixture_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(package, scripts / "__init__.py", submodule_search_locations=[str(scripts)])
    module = importlib.util.module_from_spec(spec)
    sys.modules[package] = module
    spec.loader.exec_module(module)
    modules = {}
    for owner in OWNERS:
        name = package + "." + owner
        spec = importlib.util.spec_from_file_location(name, scripts / f"{owner}.py")
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        modules[owner] = module
    deletions, tracked, git_calls = [], [], []

    def intercepted_delete(path, *args, **kwargs):
        deletions.append(Path(path))
        assert Path(path).is_relative_to(own) or Path(path).is_relative_to(sibling)
        assert not kwargs.get("ignore_errors", False)

    def fixture_git(argv, *args, **kwargs):
        git_calls.append(argv)
        assert kwargs.get("check") is False
        assert argv[0] == "git"
        root = Path(argv[argv.index("-C") + 1])
        assert root in (own, sibling)
        if "--verify" in argv:
            return SimpleNamespace(returncode=0, stdout="1" * 40 + "\n", stderr="")
        if "rev-parse" in argv:
            return SimpleNamespace(returncode=0, stdout=str(root) + "\n", stderr="")
        assert ("ls-files" in argv or "ls-tree" in argv) and "--literal-pathspecs" in argv
        return SimpleNamespace(returncode=0, stdout="\0".join(tracked), stderr="")

    monkeypatch.setattr(shutil, "rmtree", intercepted_delete)
    monkeypatch.setattr(subprocess, "run", fixture_git)
    try:
        yield SimpleNamespace(own=own, sibling=sibling, modules=modules, deletions=deletions, tracked=tracked, git_calls=git_calls)
    finally:
        for name in tuple(sys.modules):
            if name == package or name.startswith(package + "."):
                del sys.modules[name]


def invoke(estates, owner, **kwargs):
    module = estates.modules[owner]
    operation = module.execute_migration if owner == OWNERS[2] else module.run_synthesis
    assert "apply" in inspect.signature(operation).parameters, "plan/apply API required before invoking a legacy writer"
    return operation(**kwargs)


def fixture_git(root, arguments, *, overrides=None):
    names = ("PATH", "SYSTEMROOT", "WINDIR", "COMSPEC", "TEMP", "TMP", "SYSTEMDRIVE")
    environment = {name: os.environ[name] for name in names if name in os.environ}
    environment.update({
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_CONFIG_SYSTEM": os.devnull, "GIT_TERMINAL_PROMPT": "0",
    })
    environment.update(overrides or {})
    result = subprocess.run(
        ["git", "-C", str(root), *arguments], env=environment,
        capture_output=True, text=True, check=False, timeout=30,
    )
    assert result.returncode == 0, result.stderr
    return result


@pytest.fixture
def committed_estate(tmp_path):
    root = seed(tmp_path / "committed")
    template = tmp_path / "empty-git-template"
    template.mkdir()
    fixture_git(root, ["init", "--quiet", "--template=" + str(template)])
    relative = "omega_engine/moscow/govt/contracts/_archive/nested/history.txt"
    fixture_git(root, ["add", "--", relative])
    fixture_git(root, ["-c", "user.name=Migration fixture", "-c", "user.email=fixture@example.invalid",
                       "-c", "commit.gpgsign=false", "commit", "--quiet", "-m", "Fixture custody"])
    name = "real_migration_safety_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(name, source_root() / "scripts" / f"{OWNERS[0]}.py")
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    try:
        yield SimpleNamespace(root=root, archive=root / "omega_engine/moscow/govt/contracts/_archive",
                              relative=relative, module=module, template=template)
    finally:
        del sys.modules[name]


def test_alternate_empty_index_cannot_hide_tracked_deletion(committed_estate, monkeypatch):
    estate = committed_estate
    alternate = estate.root / "empty-index"
    fixture_git(estate.root, ["read-tree", "--empty"], overrides={"GIT_INDEX_FILE": str(alternate)})
    monkeypatch.setenv("GIT_INDEX_FILE", str(alternate))
    before = (estate.root / estate.relative).read_bytes()
    with pytest.raises(ValueError, match="TRACKED_DELETE_REFUSED"):
        estate.module.validate_deletions(estate.root, [estate.archive])
    assert (estate.root / estate.relative).read_bytes() == before


def test_staged_index_removal_cannot_hide_head_tracked_deletion(committed_estate):
    estate = committed_estate
    fixture_git(estate.root, ["rm", "--cached", "--", estate.relative])
    before = (estate.root / estate.relative).read_bytes()
    with pytest.raises(ValueError, match="TRACKED_DELETE_REFUSED"):
        estate.module.validate_deletions(estate.root, [estate.archive])
    assert (estate.root / estate.relative).read_bytes() == before


def test_git_directory_override_cannot_hide_tracked_deletion(committed_estate, tmp_path, monkeypatch):
    estate = committed_estate
    foreign = tmp_path / "foreign-git"
    foreign.mkdir()
    fixture_git(foreign, ["init", "--quiet", "--template=" + str(estate.template)])
    monkeypatch.setenv("GIT_DIR", str(foreign / ".git"))
    monkeypatch.setenv("GIT_WORK_TREE", str(estate.root))
    before = (estate.root / estate.relative).read_bytes()
    with pytest.raises(ValueError, match="TRACKED_DELETE_REFUSED"):
        estate.module.validate_deletions(estate.root, [estate.archive])
    assert (estate.root / estate.relative).read_bytes() == before


def test_untracked_tree_is_admitted_by_real_head_and_index(committed_estate):
    estate = committed_estate
    untracked = estate.root / "omega_engine/moscow/govt/contracts/untracked"
    untracked.mkdir()
    payload = untracked / "retained.txt"
    payload.write_text("untracked fixture bytes", encoding="utf-8")
    estate.module.validate_deletions(estate.root, [untracked])
    assert payload.read_text(encoding="utf-8") == "untracked fixture bytes"


def test_git_repo_index_and_config_overrides_are_filtered(estates, monkeypatch):
    poisoned = (
        "GIT_DIR", "GIT_WORK_TREE", "GIT_COMMON_DIR", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY",
        "GIT_CONFIG_COUNT", "GIT_CONFIG_KEY_0", "GIT_CONFIG_VALUE_0", "GIT_CONFIG_PARAMETERS",
    )
    for name in poisoned:
        monkeypatch.setenv(name, "synthetic-override")
    monkeypatch.setenv("GIT_CONFIG_GLOBAL", "synthetic-global-config")
    original = subprocess.run
    environments = []

    def capture(*args, **kwargs):
        environments.append(kwargs["env"])
        return original(*args, **kwargs)

    monkeypatch.setattr(subprocess, "run", capture)
    archive = estates.own / "omega_engine/moscow/govt/contracts/_archive"
    estates.modules[OWNERS[0]].validate_deletions(estates.own, [archive])
    assert environments
    for environment in environments:
        assert all(name not in environment for name in poisoned)
        assert environment["GIT_CONFIG_GLOBAL"] == os.devnull
        assert environment["GIT_CONFIG_SYSTEM"] == os.devnull
        assert environment["GIT_CONFIG_NOSYSTEM"] == "1"
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_default_is_plan_without_writes(estates, owner):
    before = snapshot(estates.own), snapshot(estates.sibling)
    plan = invoke(estates, owner)
    assert plan["status"] == "PLAN_ONLY"
    assert plan["repo_root"] == str(estates.own)
    assert plan["delete_targets"]
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions and not estates.git_calls


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_apply_only_selected_checkout(estates, owner):
    before = snapshot(estates.own), snapshot(estates.sibling)
    result = invoke(estates, owner, repo_root=estates.sibling, apply=True)
    assert result["status"] == "APPLIED"
    assert snapshot(estates.own) == before[0]
    assert snapshot(estates.sibling) != before[1]
    assert estates.deletions
    assert all(path.is_relative_to(estates.sibling) for path in estates.deletions)


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_tracked_deletion_refuses_before_any_write(estates, owner):
    tracked = "contracts_prompts/message.contract.yaml" if owner == OWNERS[2] else "_archive/nested/history.txt"
    estates.tracked.append("omega_engine/moscow/govt/contracts/" + tracked)
    before = snapshot(estates.own), snapshot(estates.sibling)
    with pytest.raises(ValueError, match="TRACKED_DELETE_REFUSED"):
        invoke(estates, owner, apply=True)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_nonboolean_apply_refuses(estates, owner):
    before = snapshot(estates.own), snapshot(estates.sibling)
    with pytest.raises(TypeError, match="apply must be bool"):
        invoke(estates, owner, apply="yes")
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_markerless_root_refuses(estates, owner, tmp_path):
    unrelated = tmp_path / "unrelated"
    unrelated.mkdir()
    with pytest.raises(ValueError, match="marker|needs"):
        invoke(estates, owner, repo_root=unrelated, apply=True)
    assert not list(unrelated.iterdir())
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_unknown_git_inventory_refuses_before_writes(estates, owner, monkeypatch):
    def unavailable(*args, **kwargs):
        return SimpleNamespace(returncode=128, stdout="", stderr="fixture inventory unavailable")

    before = snapshot(estates.own), snapshot(estates.sibling)
    monkeypatch.setattr(subprocess, "run", unavailable)
    with pytest.raises(ValueError, match="GIT_STATE_UNAVAILABLE"):
        invoke(estates, owner, apply=True)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_nested_reparse_refuses_before_writes(estates, owner, monkeypatch):
    target = estates.own / "omega_engine/moscow/govt/contracts/_archive/nested"
    original = Path.lstat

    def flagged(path, *args, **kwargs):
        info = original(path, *args, **kwargs)
        if path == target:
            return SimpleNamespace(st_mode=info.st_mode, st_file_attributes=0x400)
        return info

    before = snapshot(estates.own), snapshot(estates.sibling)
    monkeypatch.setattr(Path, "lstat", flagged)
    with pytest.raises(ValueError, match="symlink/reparse"):
        invoke(estates, owner, apply=True)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
@pytest.mark.parametrize("location", ("root", "output"))
def test_root_or_output_reparse_refuses_before_writes(estates, owner, location, monkeypatch):
    target = estates.own if location == "root" else estates.modules[owner].REGIME_DIR
    target.mkdir(parents=True, exist_ok=True)
    original = Path.lstat

    def flagged(path, *args, **kwargs):
        info = original(path, *args, **kwargs)
        if path == target:
            return SimpleNamespace(st_mode=info.st_mode, st_file_attributes=0x400)
        return info

    before = snapshot(estates.own), snapshot(estates.sibling)
    monkeypatch.setattr(Path, "lstat", flagged)
    with pytest.raises(ValueError, match="symlink/reparse"):
        invoke(estates, owner, apply=True)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_foreign_git_toplevel_refuses_before_writes(estates, owner, monkeypatch):
    def foreign(*args, **kwargs):
        return SimpleNamespace(returncode=0, stdout=str(estates.sibling) + "\n", stderr="")

    before = snapshot(estates.own), snapshot(estates.sibling)
    monkeypatch.setattr(subprocess, "run", foreign)
    with pytest.raises(ValueError, match="GIT_STATE_UNAVAILABLE"):
        invoke(estates, owner, apply=True)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("operation", (
    "migrate_prompts", "migrate_providers", "migrate_system",
    "update_projection_manifest", "purge_legacy_folders",
))
def test_packet_suboperations_default_to_plans(estates, operation):
    before = snapshot(estates.own), snapshot(estates.sibling)
    plan = getattr(estates.modules[OWNERS[2]], operation)()
    assert plan["status"] == "PLAN_ONLY"
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions and not estates.git_calls


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_cli_default_emits_plan(estates, owner, capsys):
    before = snapshot(estates.own), snapshot(estates.sibling)
    assert estates.modules[owner].main(["--repo-root", str(estates.sibling)]) == 0
    plan = json.loads(capsys.readouterr().out)
    assert plan["status"] == "PLAN_ONLY" and plan["repo_root"] == str(estates.sibling)
    assert (snapshot(estates.own), snapshot(estates.sibling)) == before
    assert not estates.deletions


@pytest.mark.parametrize("owner", OWNERS, ids=OWNER_IDS)
def test_source_has_no_absolute_root_or_unguarded_delete(owner):
    tree = ast.parse((source_root() / "scripts" / f"{owner}.py").read_text(encoding="utf-8"))
    for node in ast.walk(tree):
        if isinstance(node, ast.Assign) and any(isinstance(target, ast.Name) and target.id == "REPO_ROOT" for target in node.targets):
            literals = [value.value for value in ast.walk(node.value) if isinstance(value, ast.Constant) and isinstance(value.value, str)]
            assert not any(Path(value).is_absolute() or PureWindowsPath(value).is_absolute() for value in literals)
        if isinstance(node, ast.Call) and isinstance(node.func, ast.Attribute) and node.func.attr == "rmtree":
            assert any(isinstance(branch, ast.If) and isinstance(branch.test, ast.Name) and branch.test.id == "apply" and node in [child for statement in branch.body for child in ast.walk(statement)] for branch in ast.walk(tree))
        if isinstance(node, ast.Call):
            assert ast.unparse(node.func) != "sys.path.insert"
