"""Real Git-object controls for the reviewer roster and package CLI."""

from __future__ import annotations

import hashlib
import json
import subprocess
import sys
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_governance.infrastructure.cicd_process_flow import review_pr as review
from omega_engine_governance.infrastructure.cicd_process_flow import review_repository
from omega_engine_governance.infrastructure.cicd_process_flow.review_contracts import ReviewRefusal
from omega_engine_operations.domain.cicd import TrustedEvaluatorAnchorV1
from omega_engine_operations.infrastructure.cicd.local_ci_repository import _anchor_path_pairs

MODULE = "omega_engine_governance.infrastructure.cicd_process_flow.review_pr"


def _git(root: Path, *arguments: str, text: str | None = None) -> str:
    return subprocess.run(
        [
            "git", "-C", str(root), "-c", "user.name=Review Test",
            "-c", "user.email=review@example.invalid", "-c", "commit.gpgsign=false",
            *arguments,
        ],
        input=text, text=True, capture_output=True, check=True, timeout=30,
    ).stdout.strip()


@pytest.fixture(scope="module")
def baseline(tmp_path_factory: pytest.TempPathFactory):
    root = tmp_path_factory.mktemp("review-roster")
    _git(root, "init", "--quiet")
    pairs = _anchor_path_pairs()
    for relative in dict.fromkeys(path for _, path in pairs):
        path = root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(f"evaluator fixture: {relative}\n", encoding="utf-8")
    _git(root, "add", "--", *(path for _, path in pairs))
    _git(root, "commit", "--quiet", "-m", "trusted baseline")
    head = _git(root, "rev-parse", "HEAD")
    blobs = {}
    for record in _git(root, "ls-tree", "-r", "-z", head).split("\0"):
        if record:
            metadata, relative = record.split("\t", 1)
            blobs[relative] = metadata.split()[2]
    anchors = tuple(
        TrustedEvaluatorAnchorV1(
            name=name, path=path, blob_oid=blobs[path],
            content_sha256=hashlib.sha256((root / path).read_bytes()).hexdigest(),
        )
        for name, path in pairs
    )
    return root, head, anchors


def _candidate(root: Path, base: str, updates: list[tuple[str, str, str]]) -> str:
    _git(root, "read-tree", base)
    try:
        for mode, oid, path in updates:
            _git(root, "update-index", "--cacheinfo", f"{mode},{oid},{path}")
        tree = _git(root, "write-tree")
        return _git(root, "commit-tree", tree, "-p", base, text="candidate\n")
    finally:
        _git(root, "read-tree", base)


def test_current_full_producer_roster_passes_real_git_preflight(baseline) -> None:
    root, head, anchors = baseline
    assert len(anchors) == 23
    review_repository.validate_protected_anchors_before_materialization(
        root, candidate_head=head, trusted_baseline=anchors,
    )


@pytest.mark.parametrize("kind", ["short", "legacy21", "empty", "extra", "duplicate", "reordered", "wrong_path", "wrong_name", "duck_type", "malformed", "list_container"])
def test_invalid_roster_refuses_before_git(baseline, monkeypatch, kind) -> None:
    root, head, original = baseline
    anchors = list(original)
    if kind == "short":
        anchors.pop()
    elif kind == "legacy21":
        anchors = anchors[:21]
    elif kind == "empty":
        anchors = []
    elif kind == "extra":
        anchors.append(anchors[-1])
    elif kind == "duplicate":
        anchors[-1] = anchors[0]
    elif kind == "reordered":
        anchors.reverse()
    elif kind == "wrong_path":
        anchors[0] = anchors[0].model_copy(update={"path": "unprotected/other.py"})
    elif kind == "wrong_name":
        anchors[0] = anchors[0].model_copy(update={"name": "different_gate"})
    elif kind == "duck_type":
        anchors[0] = SimpleNamespace(**anchors[0].model_dump())
    elif kind == "malformed":
        raw = anchors[0].model_dump()
        raw["blob_oid"] = "not-a-git-oid"
        anchors[0] = TrustedEvaluatorAnchorV1.model_construct(**raw)
    monkeypatch.setattr(
        review_repository, "run_git",
        lambda *_args, **_kwargs: pytest.fail("invalid roster read candidate Git"),
    )
    with pytest.raises(ReviewRefusal, match="INVALID_TRUSTED_BASELINE"):
        review_repository.validate_protected_anchors_before_materialization(
            root, candidate_head=head,
            trusted_baseline=anchors if kind == "list_container" else tuple(anchors),
        )


@pytest.mark.parametrize("mode", ["120000", "160000"])
def test_nonregular_git_objects_refuse_even_with_same_content(baseline, mode) -> None:
    root, base, anchors = baseline
    anchor = anchors[-1]
    oid = anchor.blob_oid if mode == "120000" else base
    head = _candidate(root, base, [(mode, oid, anchor.path)])
    with pytest.raises(ReviewRefusal, match="PROTECTED_EVALUATOR_ANCHOR_MISMATCH") as error:
        review_repository.validate_protected_anchors_before_materialization(
            root, candidate_head=head, trusted_baseline=anchors,
        )
    assert anchor.path in error.value.detail


def test_preflight_reports_every_changed_protected_path(baseline) -> None:
    root, base, anchors = baseline
    paths = list(dict.fromkeys(anchor.path for anchor in anchors))[:2]
    oid = _git(root, "hash-object", "-w", "--stdin", text="changed evaluator\n")
    head = _candidate(root, base, [("100644", oid, path) for path in paths])
    with pytest.raises(ReviewRefusal, match="PROTECTED_EVALUATOR_ANCHOR_MISMATCH") as error:
        review_repository.validate_protected_anchors_before_materialization(
            root, candidate_head=head, trusted_baseline=anchors,
        )
    assert all(path in error.value.detail for path in paths)


@pytest.mark.parametrize("arguments,exit_code", [(["--help"], 0), ([], 2)])
def test_real_module_invokes_argument_parser(arguments, exit_code) -> None:
    result = subprocess.run(
        [sys.executable, "-m", MODULE, *arguments],
        text=True, capture_output=True, check=False, timeout=60,
    )
    assert result.returncode == exit_code
    assert "--trusted-repository" in result.stdout + result.stderr
    if exit_code == 0:
        assert "--json" in result.stdout


def test_direct_file_reports_supported_package_command() -> None:
    result = subprocess.run(
        [sys.executable, str(Path(review.__file__).resolve()), "--help"],
        text=True, capture_output=True, check=False, timeout=30,
    )
    assert result.returncode == 2
    assert f"-m {MODULE}" in result.stderr
    assert "ModuleNotFoundError" not in result.stderr


@pytest.mark.parametrize("exit_code", [0, 1])
def test_json_cli_preserves_actual_verdict_and_exit(monkeypatch, capsys, tmp_path, exit_code) -> None:
    result = {"pr_number": "9", "verdict": "REFUSE_UNTIL_WITNESSED" if exit_code else "PREFLIGHT_PASS", "exit_code": exit_code, "checks": [{"name": "locus", "detail": "retained reason"}]}
    monkeypatch.setattr(review, "audit_pr", lambda *_args, **_kwargs: result)
    observed = review.main(["9", "--trusted-repository", str(tmp_path), "--trusted-head", "a" * 40, "--no-comment", "--json"])
    assert observed == exit_code
    assert json.loads(capsys.readouterr().out) == result


def test_json_cli_retains_pre_audit_operational_refusal(monkeypatch, capsys, tmp_path) -> None:
    def refuse(*_args, **_kwargs):
        raise ReviewRefusal("TRUSTED_HEAD_MOVED", "current trusted head differs")

    monkeypatch.setattr(review, "audit_pr", refuse)
    status = review.main(["9", "--trusted-repository", str(tmp_path), "--trusted-head", "a" * 40, "--no-comment", "--json"])
    result = json.loads(capsys.readouterr().out)
    assert status == result["exit_code"] == 1
    assert result["verdict"] == "REFUSE_UNTIL_WITNESSED"
    assert "TRUSTED_HEAD_MOVED" in result["operational_failures"][0]
