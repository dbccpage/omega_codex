"""Applied governance receipt status comes from the run, not a fixed PASS."""

from __future__ import annotations

import importlib.util
import json
import os
import subprocess
import sys
import uuid
from pathlib import Path

SCRIPT = "reorganize_governance_contracts.py"


def source_root():
    for parent in Path(__file__).resolve().parents:
        if (parent / "scripts" / SCRIPT).is_file():
            return parent
    raise RuntimeError("governance reorganize script not found")


def load_module():
    name = "governance_receipt_" + uuid.uuid4().hex
    spec = importlib.util.spec_from_file_location(name, source_root() / "scripts" / SCRIPT)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return name, module


def git(root, *args):
    keep = ("PATH", "PATHEXT", "SYSTEMROOT", "WINDIR", "COMSPEC", "TEMP", "TMP", "SYSTEMDRIVE")
    env = {name: os.environ[name] for name in keep if name in os.environ}
    env.update({
        "GIT_CONFIG_NOSYSTEM": "1",
        "GIT_CONFIG_GLOBAL": os.devnull,
        "GIT_CONFIG_SYSTEM": os.devnull,
        "GIT_TERMINAL_PROMPT": "0",
    })
    result = subprocess.run(
        ["git", "-C", str(root), *args],
        capture_output=True,
        text=True,
        check=False,
        env=env,
        timeout=30,
    )
    assert result.returncode == 0, result.stderr
    return result


def seed(root, contracts):
    root.mkdir()
    (root / "pyproject.toml").write_text("[project]\nname='fixture'\nversion='0'\n", encoding="utf-8")
    directory = root / "omega_engine/moscow/govt/contracts"
    directory.mkdir(parents=True)
    for name, body in contracts:
        (directory / name).write_text(body, encoding="utf-8")
    return root


def commit_contracts(root, tmp_path):
    template = tmp_path / "git-template"
    template.mkdir()
    git(root, "init", "--quiet", "--template=" + str(template))
    git(root, "add", "--", "omega_engine/moscow/govt/contracts")
    git(
        root,
        "-c", "user.name=Governance fixture",
        "-c", "user.email=fixture@example.invalid",
        "-c", "commit.gpgsign=false",
        "commit", "--quiet", "-m", "Fixture custody",
    )


def receipt_path(root):
    return root / "artifacts/governance_contracts_migration_receipt.json"


def test_default_remains_plan_and_does_not_store_pass(tmp_path):
    root = seed(tmp_path / "plan", (
        ("tracked.yaml", "kind: rust_file_contract\ncontract_id: urn:omega:tracked:sample\n"),
    ))
    name, module = load_module()
    try:
        assert module.parse_args([]).apply is False
        plan = module.execute_reorganization(repo_root=root)
    finally:
        del sys.modules[name]
    assert plan["status"] == "PLAN_ONLY"
    assert not receipt_path(root).exists()
    assert (root / "omega_engine/moscow/govt/contracts/tracked.yaml").is_file()


def test_failed_apply_does_not_store_pass_or_delete_tracked_files(tmp_path):
    root = seed(tmp_path / "tracked", (
        ("tracked.yaml", "kind: rust_file_contract\ncontract_id: urn:omega:tracked:sample\n"),
    ))
    commit_contracts(root, tmp_path)
    source = root / "omega_engine/moscow/govt/contracts/tracked.yaml"
    before = source.read_bytes()
    name, module = load_module()
    try:
        result = module.execute_reorganization(repo_root=root, apply=True)
    finally:
        del sys.modules[name]
    stored = json.loads(receipt_path(root).read_text(encoding="utf-8"))
    assert result["status"] == stored["status"] == "FAIL"
    assert stored["status"] != "PASS"
    assert any(item["reason"] == "TRACKED_DELETE_REFUSED" for item in stored["failures"])
    assert source.read_bytes() == before
    archive = root / "omega_engine/moscow/govt/contracts/_archive"
    assert not any(archive.glob("tracked.yaml"))


def test_slug_collision_apply_does_not_store_pass(tmp_path):
    root = seed(tmp_path / "collision", (
        ("a.yaml", "contract_id: urn:omega:same\nkind: math\ntitle: first\n"),
        ("b.yaml", "contract_id: urn:omega:same\nkind: math\ntitle: second\n"),
    ))
    name, module = load_module()
    try:
        result = module.execute_reorganization(repo_root=root, apply=True)
    finally:
        del sys.modules[name]
    stored = json.loads(receipt_path(root).read_text(encoding="utf-8"))
    assert result["status"] == stored["status"] == "FAIL"
    assert stored["status"] != "PASS"
    assert any(item["reason"] == "OVERWRITE_CONFLICT" for item in stored["failures"])
    written = (root / "omega_engine/moscow/govt/_law/10_math/general/same.contract.yaml").read_text(encoding="utf-8")
    assert "first" in written
    assert "second" not in written
    assert (root / "omega_engine/moscow/govt/contracts/a.yaml").is_file()
    assert (root / "omega_engine/moscow/govt/contracts/b.yaml").is_file()


def test_clean_apply_status_comes_from_the_run(tmp_path):
    root = seed(tmp_path / "clean", (
        ("sample.yaml", "contract_id: urn:omega:sample\nkind: math\ntitle: kept\n"),
    ))
    name, module = load_module()
    try:
        result = module.execute_reorganization(repo_root=root, apply=True)
    finally:
        del sys.modules[name]
    stored = json.loads(receipt_path(root).read_text(encoding="utf-8"))
    assert result["status"] == stored["status"] == "PASS"
    assert stored["failures"] == []
    assert (root / "omega_engine/moscow/govt/contracts/sample.yaml").is_file()
