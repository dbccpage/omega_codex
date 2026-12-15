"""Governance entry paths and bootstrap refusals. AuthorityEffect: None."""

import os
import re
import subprocess
from pathlib import Path

import pytest

from omega_engine_governance.infrastructure.swarm_control.swarm_bootstrap_document_control import (
    DocumentControlError,
    compute_k0_a_control_bundle,
)

ROOT = Path(__file__).resolve().parents[3]
GOV = ROOT / "omega_engine_governance"


@pytest.fixture(autouse=True)
def clean_git_env(monkeypatch):
    count = int(os.environ.get("GIT_CONFIG_COUNT", "0"))
    for i in range(count):
        monkeypatch.delenv(f"GIT_CONFIG_KEY_{i}", raising=False)
        monkeypatch.delenv(f"GIT_CONFIG_VALUE_{i}", raising=False)
    monkeypatch.delenv("GIT_CONFIG_COUNT", raising=False)


def one_commit_repo(tmp_path: Path, include_root: bool) -> str:
    subprocess.run(["git", "init", "-b", "main"], cwd=tmp_path, check=True, capture_output=True)
    subprocess.run(["git", "config", "user.name", "K0 Test"], cwd=tmp_path, check=True)
    subprocess.run(["git", "config", "user.email", "k0@example.invalid"], cwd=tmp_path, check=True)
    path = tmp_path / (
        "omega_engine_ppo/_master_documents/placeholder" if include_root else "a.txt"
    )
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text("fixture\n", encoding="utf-8")
    subprocess.run(["git", "add", "--all"], cwd=tmp_path, check=True)
    subprocess.run(
        ["git", "commit", "-m", "fixture"], cwd=tmp_path, check=True, capture_output=True
    )
    return subprocess.run(
        ["git", "rev-parse", "HEAD"], cwd=tmp_path, check=True, capture_output=True, text=True
    ).stdout.strip()


def test_readme_tree_paths_exist():
    text = (GOV / "README.md").read_text(encoding="utf-8")
    block = text.split("```text", 1)[1].split("```", 1)[0]
    names = re.findall(r"[├└]── ([\w.]+/?)", block)
    assert len(names) == 16
    assert [
        name
        for name in names
        if not any((GOV / parent / name).exists() for parent in ("", "_law", "contracts"))
    ] == []


def test_readme_lead_claims_no_enforcement():
    text = (GOV / "README.md").read_text(encoding="utf-8")
    assert "legal verification engine" not in text
    assert "machine-executable legal governance" not in text


def test_bootstrap_missing_master_documents_is_named(tmp_path):
    head = one_commit_repo(tmp_path, False)
    with pytest.raises(DocumentControlError) as refused:
        compute_k0_a_control_bundle(tmp_path, candidate_oid=head)
    assert refused.value.code == "PLANNING_PATH_MISSING"
    assert "omega_engine_ppo/_master_documents" in refused.value.message


def test_bootstrap_existing_root_missing_blob_is_distinct(tmp_path):
    head = one_commit_repo(tmp_path, True)
    with pytest.raises(DocumentControlError) as refused:
        compute_k0_a_control_bundle(tmp_path, candidate_oid=head)
    assert refused.value.code == "CANDIDATE_BLOB_MISSING"
