"""Unit tests for Woland Swarm CLI entrypoint.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import json
import shutil
import subprocess
from pathlib import Path

import pytest

from omega_engine_operating_system.adapters.intelligence_custody.intelligence_root import (
    INTELLIGENCE_ROOT_ENV,
    IntelligenceRootUnresolvedError,
    resolve_intelligence_repo_root,
    try_resolve_intelligence_repo_root,
)
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.use_cases.skill_run_persistence import parse_dda_actions


@pytest.fixture(autouse=True)
def _intelligence_root_is_tmp(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    """Pin run output to tmp_path even when --basetemp sits inside a git worktree."""
    monkeypatch.setenv(INTELLIGENCE_ROOT_ENV, str(tmp_path))


def test_cli_run_bout_fixture(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "write add function",
            "--max-rounds",
            "2",
            "--fixture",
        ]
    )
    assert exit_code == 0


def test_cli_run_bout_with_request_admission(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "write add function",
            "--fixture",
            "--request-admission",
        ]
    )
    assert exit_code == 0


def test_cli_nonfixture_bout_without_instruction_admission_refuses_before_execution(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """No non-fixture CLI bout reaches its executor without typed instruction ingress."""
    monkeypatch.chdir(tmp_path)
    exit_code = main(["run-bout", "--objective", "live objective", "--task-key", "live_01"])
    assert exit_code == 2
    assert "REFUSED INSTRUCTION_INGRESS_UNBOUND" in capsys.readouterr().err
    assert not (tmp_path / "_ic" / "woland" / "runs" / "live_01").exists()


def test_cli_live_flag_cannot_bypass_instruction_ingress(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        ["run-bout", "--objective", "live objective", "--task-key", "live_flag_01", "--live"]
    )
    assert exit_code == 2
    assert "REFUSED LIVE_EXECUTION_UNAVAILABLE" in capsys.readouterr().err
    assert not (tmp_path / "_ic" / "woland" / "runs" / "live_flag_01").exists()


def test_cli_fixture_bout_reports_it_was_not_authorized(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    monkeypatch.chdir(tmp_path)
    assert (
        main(["run-bout", "--objective", "fixture", "--fixture", "--task-key", "fx", "--no-digest"])
        == 0
    )
    out = capsys.readouterr().out
    assert "authorized=False" in out
    summary = json.loads(
        (tmp_path / "_ic" / "woland" / "runs" / "fx" / "summary.json").read_text(
            encoding="utf-8"
        )
    )
    assert summary["status"] == "NOT_MEASURED"


def test_cli_requires_subcommand() -> None:
    with pytest.raises(SystemExit):
        main([])


def test_cli_multiple_invocations_no_collision(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_1 = main(["run-bout", "--objective", "same objective", "--fixture", "--no-digest"])
    assert exit_1 == 0

    exit_2 = main(["run-bout", "--objective", "same objective", "--fixture", "--no-digest"])
    assert exit_2 == 0

    runs_dir = tmp_path / "_ic" / "woland" / "runs"
    assert runs_dir.exists()
    run_folders = [p for p in runs_dir.iterdir() if p.is_dir()]
    assert len(run_folders) == 2


def test_cli_explicit_task_key(monkeypatch: pytest.MonkeyPatch, tmp_path: Path) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "custom key objective",
            "--fixture",
            "--task-key",
            "my_explicit_key_42",
            "--no-digest",
        ]
    )
    assert exit_code == 0
    expected_dir = tmp_path / "_ic" / "woland" / "runs" / "my_explicit_key_42"
    assert expected_dir.exists()
    assert (expected_dir / "receipt.json").exists()


def test_cli_duplicate_explicit_task_key_fails_gracefully(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_1 = main(
        [
            "run-bout",
            "--objective",
            "first run",
            "--fixture",
            "--task-key",
            "duplicate_key_01",
            "--no-digest",
        ]
    )
    assert exit_1 == 0

    exit_2 = main(
        [
            "run-bout",
            "--objective",
            "second run",
            "--fixture",
            "--task-key",
            "duplicate_key_01",
            "--no-digest",
        ]
    )
    assert exit_2 == 2


def test_cli_degenerate_objective_key_generation(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "???---+++###",
            "--fixture",
            "--no-digest",
        ]
    )
    assert exit_code == 0
    runs_dir = tmp_path / "_ic" / "woland" / "runs"
    run_folders = [p for p in runs_dir.iterdir() if p.is_dir()]
    assert len(run_folders) == 1
    assert run_folders[0].name.startswith("task_run_")


def _write_skill_inputs(tmp_path: Path) -> dict[str, Path]:
    novella = tmp_path / "in_novella.md"
    novella.write_text("# Act I\n\nWoland weighs the claim.\n", encoding="utf-8")
    dda = tmp_path / "in_dda.jsonl"
    rows = [
        {"act": "Act I", "letter": "C", "action": "frame carrier"},
        {"act": "Act VII", "letter": "T", "action": "terminalize"},
    ]
    dda.write_text("".join(json.dumps(row) + "\n" for row in rows), encoding="utf-8")
    summary = tmp_path / "in_summary.json"
    summary.write_text(json.dumps({"phi1": "0"}), encoding="utf-8")
    return {"novella": novella, "dda": dda, "summary": summary}


def _persist_args(
    inputs: dict[str, Path], task_key: str, verdict: str = "OPEN_RESIDUAL", digest: bool = False
) -> list[str]:
    args = [
        "persist-run",
        "--objective",
        "audit a claim",
        "--task-key",
        task_key,
        "--novella",
        str(inputs["novella"]),
        "--dda-actions",
        str(inputs["dda"]),
        "--summary",
        str(inputs["summary"]),
        "--verdict",
        verdict,
    ]
    if not digest:
        args.append("--no-digest")
    return args


def test_persist_run_writes_digest_bound_reported_bundle_v2(tmp_path: Path) -> None:
    """persist-run writes the v2 reported bundle; every file is bound by digest.

    The v1 five-file layout (novella.md, dda_actions.jsonl) was replaced by
    uns.md, the single ddc.jsonl tape that carries the supplied DDA rows, the
    uts.jsonl trace and the mam/ rendering. This test pins that layout.
    """
    inputs = _write_skill_inputs(tmp_path)
    assert main(_persist_args(inputs, "skill_run_01")) == 0

    run_dir = tmp_path / "_ic" / "woland" / "runs" / "skill_run_01"
    names = sorted(p.name for p in run_dir.iterdir())
    assert names == ["ddc.jsonl", "mam", "receipt.json", "summary.json", "uns.md", "uts.jsonl"]
    assert sorted(p.name for p in (run_dir / "mam").iterdir()) == ["mam.md", "mam.pdf", "mam.tex"]

    receipt = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
    for name, key in (
        ("uns.md", "uns_sha256"),
        ("ddc.jsonl", "ddc_sha256"),
        ("summary.json", "summary_sha256"),
        ("uts.jsonl", "uts_sha256"),
        ("mam/mam.md", "mam_md_sha256"),
        ("mam/mam.tex", "mam_tex_sha256"),
        ("mam/mam.pdf", "mam_pdf_sha256"),
    ):
        assert receipt[key] == hashlib.sha256((run_dir / name).read_bytes()).hexdigest(), name
    assert receipt["ddc_trace_hash"] == "sha256:" + receipt["ddc_sha256"]
    assert receipt["schema"] == "omega.woland.skill-run-receipt.v1"
    assert receipt["bundle_schema_version"] == "omega.woland.reported-run-bundle.v2"
    assert receipt["authority_effect"] == "None"
    assert receipt["terminal_verdict"] == "OPEN_RESIDUAL"

    rows = [
        json.loads(line)
        for line in (run_dir / "ddc.jsonl").read_text(encoding="utf-8").splitlines()
    ]
    assert [row["payload"]["letter"] for row in rows] == ["C", "T"]
    assert [row["sequence"] for row in rows] == [0, 1]
    assert rows[0]["parent_sha256"] is None
    assert rows[1]["parent_sha256"] == rows[0]["record_sha256"]
    assert receipt["ddc_head_sha256"] == rows[1]["record_sha256"]

    summary = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))
    assert summary["phi1"] == "0"
    assert summary["receipt_id"] == receipt["receipt_id"]
    assert summary["dda_actions_supplied"] is True


def test_persist_run_refuses_to_overwrite(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    assert main(_persist_args(inputs, "skill_run_dup")) == 0
    run_dir = tmp_path / "_ic" / "woland" / "runs" / "skill_run_dup"
    before = (run_dir / "receipt.json").read_bytes()

    assert main(_persist_args(inputs, "skill_run_dup", verdict="REFUSE")) == 2
    assert (run_dir / "receipt.json").read_bytes() == before


def test_persist_run_refuses_unknown_ddc_letter(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    inputs["dda"].write_text(json.dumps({"letter": "Z"}) + "\n", encoding="utf-8")
    assert main(_persist_args(inputs, "skill_run_bad_letter")) == 2
    assert not (tmp_path / "_ic" / "woland" / "runs" / "skill_run_bad_letter").exists()


def test_persist_run_refuses_empty_novella(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    inputs["novella"].write_text("  \n", encoding="utf-8")
    assert main(_persist_args(inputs, "skill_run_empty")) == 2


def test_persist_run_refuses_summary_verdict_conflict(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    inputs["summary"].write_text(
        json.dumps({"terminal_verdict": "PASS_TO_MASTER"}), encoding="utf-8"
    )
    assert main(_persist_args(inputs, "skill_run_conflict")) == 2


def test_persist_run_refuses_pass_to_master_without_a_checker_receipt(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Counterexample: the skill could persist PASS_TO_MASTER on its own say-so."""
    inputs = _write_skill_inputs(tmp_path)
    assert main(_persist_args(inputs, "skill_run_pass", verdict="PASS_TO_MASTER")) == 2
    assert "CHECKER_RECEIPT_REQUIRED" in capsys.readouterr().err
    assert not (tmp_path / "_ic" / "woland" / "runs" / "skill_run_pass").exists()


def _receipt(verdict: str = "ACCEPTED", **overrides) -> bytes:
    record = {
        "candidate_content_sha256": "sha256:" + hashlib.sha256(b"the answer").hexdigest(),
        "checker_id": "c1_exact_checker",
        "verdict": verdict,
        **overrides,
    }
    return json.dumps(record, sort_keys=True).encode("utf-8")


def test_persist_run_binds_pass_to_master_to_the_checker_receipt_bytes(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    receipt_file = tmp_path / "checker_receipt.json"
    receipt_bytes = _receipt()
    receipt_file.write_bytes(receipt_bytes)
    args = _persist_args(inputs, "skill_run_bound", verdict="PASS_TO_MASTER")
    assert main([*args, "--checker-receipt", str(receipt_file)]) == 0
    run_dir = tmp_path / "_ic" / "woland" / "runs" / "skill_run_bound"
    digest = "sha256:" + hashlib.sha256(receipt_bytes).hexdigest()
    receipt = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
    summary = json.loads((run_dir / "summary.json").read_text(encoding="utf-8"))
    assert receipt["checker_receipt_sha256"] == digest
    assert summary["checker_receipt_sha256"] == digest
    assert bytes.fromhex(summary["checker_receipt_hex"]) == receipt_bytes
    assert summary["checker_receipt"]["verdict"] == "ACCEPTED"
    assert summary["checker_receipt"]["candidate_content_sha256"].startswith("sha256:")


def test_persist_run_no_longer_accepts_a_bare_digest(tmp_path: Path) -> None:
    """Counterexample: any 64 hex characters used to back PASS_TO_MASTER."""
    inputs = _write_skill_inputs(tmp_path)
    digest = hashlib.sha256(b"receipt held elsewhere").hexdigest()
    args = _persist_args(inputs, "skill_run_digest", verdict="PASS_TO_MASTER")
    with pytest.raises(SystemExit) as caught:
        main([*args, "--checker-receipt-sha256", digest])
    assert caught.value.code == 2
    assert not (tmp_path / "_ic" / "woland" / "runs" / "skill_run_digest").exists()


def test_persist_run_refuses_a_rejected_receipt_for_pass_to_master(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    """Counterexample: a receipt stating REJECTED used to back PASS_TO_MASTER."""
    inputs = _write_skill_inputs(tmp_path)
    receipt_file = tmp_path / "rejected.json"
    receipt_file.write_bytes(_receipt("REJECTED"))
    args = _persist_args(inputs, "skill_run_rejected", verdict="PASS_TO_MASTER")
    assert main([*args, "--checker-receipt", str(receipt_file)]) == 2
    assert "CHECKER_RECEIPT_VERDICT_MISMATCH" in capsys.readouterr().err
    assert not (tmp_path / "_ic" / "woland" / "runs" / "skill_run_rejected").exists()


def test_persist_run_refuse_with_an_accepted_receipt_is_a_mismatch(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    receipt_file = tmp_path / "accepted.json"
    receipt_file.write_bytes(_receipt("ACCEPTED"))
    args = _persist_args(inputs, "skill_run_refuse_accepted", verdict="REFUSE")
    assert main([*args, "--checker-receipt", str(receipt_file)]) == 2


def test_persist_run_refuse_with_a_rejected_receipt_is_bound(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    receipt_file = tmp_path / "rejected.json"
    receipt_file.write_bytes(_receipt("REJECTED"))
    args = _persist_args(inputs, "skill_run_refuse_rejected", verdict="REFUSE")
    assert main([*args, "--checker-receipt", str(receipt_file)]) == 0


@pytest.mark.parametrize(
    "receipt_bytes",
    [
        b"not json",
        b"[]",
        b'{"verdict": "ACCEPTED", "case": "c1"}',
        _receipt(candidate_content_sha256="abc"),
        _receipt(checker_id=""),
        _receipt(verdict="PASS"),
        b"",
    ],
    ids=[
        "not-json",
        "not-object",
        "no-candidate-digest",
        "bad-candidate-digest",
        "empty-checker-id",
        "unknown-verdict",
        "empty-file",
    ],
)
def test_persist_run_refuses_a_malformed_checker_receipt(
    tmp_path: Path, receipt_bytes: bytes
) -> None:
    inputs = _write_skill_inputs(tmp_path)
    receipt_file = tmp_path / "receipt.json"
    receipt_file.write_bytes(receipt_bytes)
    args = _persist_args(inputs, "skill_run_bad_receipt", verdict="PASS_TO_MASTER")
    assert main([*args, "--checker-receipt", str(receipt_file)]) == 2
    assert not (tmp_path / "_ic" / "woland" / "runs" / "skill_run_bad_receipt").exists()


def test_run_bout_with_a_non_ascii_objective_builds_an_ascii_task_key(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    """Counterexample: "Évaluer la preuve" produced a key the work packet refused."""
    monkeypatch.chdir(tmp_path)
    assert main(["run-bout", "--objective", "Évaluer la preuve", "--fixture", "--no-digest"]) == 0
    runs = [p.name for p in (tmp_path / "_ic" / "woland" / "runs").iterdir()]
    assert len(runs) == 1 and runs[0].isascii()


@pytest.mark.parametrize(
    "extra",
    [["--objective", "x", "--task-key", "my task"], ["--objective", " x"]],
    ids=["task-key-with-space", "unnormalized-objective"],
)
def test_run_bout_invalid_request_is_a_typed_refusal(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    extra: list[str],
) -> None:
    """Counterexample: these used to escape as a ValueError traceback."""
    monkeypatch.chdir(tmp_path)
    assert main(["run-bout", *extra, "--fixture"]) == 2
    assert "REFUSED WOLAND_REQUEST_INVALID" in capsys.readouterr().err


def test_persist_run_open_residual_needs_no_checker(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    assert main(_persist_args(inputs, "skill_run_open")) == 0
    summary = json.loads(
        (
            tmp_path / "_ic" / "woland" / "runs" / "skill_run_open" / "summary.json"
        ).read_text(encoding="utf-8")
    )
    assert summary["checker_receipt_sha256"] is None


@pytest.mark.parametrize("verdict", ["REFERENCE_SELF_CONSISTENT", "REFERENCE_SELF_INCONSISTENT"])
def test_persist_run_accepts_reference_self_consistency_labels_without_a_receipt(
    tmp_path: Path, verdict: str
) -> None:
    """Owner decision 2026-09-29: a reference scored by its own checker is an honest
    label, not a verdict on a submitted answer, so no checker receipt is needed."""
    inputs = _write_skill_inputs(tmp_path)
    task_key = f"skill_run_{verdict.lower()}"
    assert main(_persist_args(inputs, task_key, verdict=verdict)) == 0
    run_dir = tmp_path / "_ic" / "woland" / "runs" / task_key
    receipt = json.loads((run_dir / "receipt.json").read_text(encoding="utf-8"))
    assert receipt["terminal_verdict"] == verdict
    assert receipt["checker_receipt_sha256"] is None


def test_persist_run_rejects_unknown_verdict(tmp_path: Path) -> None:
    inputs = _write_skill_inputs(tmp_path)
    with pytest.raises(SystemExit):
        main(_persist_args(inputs, "skill_run_verdict", verdict="CERTIFIED"))


def test_parse_dda_actions_admits_lambda_and_rejects_non_letters() -> None:
    admitted = parse_dda_actions('{"letter": "Λ"}\n\n{"letter": "Lambda"}\n{"act": "I"}\n', native_support=DefaultNativeOperationPort())
    assert admitted.is_ok
    assert len(admitted.unwrap()) == 3
    assert parse_dda_actions('{"letter": 1}', native_support=DefaultNativeOperationPort()).unwrap_err().code == "UNKNOWN_DDC_LETTER"
    assert parse_dda_actions("[1, 2]", native_support=DefaultNativeOperationPort()).unwrap_err().code == "DDA_ACTION_NOT_OBJECT"
    assert parse_dda_actions("{nope", native_support=DefaultNativeOperationPort()).unwrap_err().code == "DDA_ACTION_INVALID_JSON"


def test_resolver_env_override_wins(tmp_path: Path) -> None:
    root = resolve_intelligence_repo_root(
        tmp_path / "elsewhere",
        environ={INTELLIGENCE_ROOT_ENV: str(tmp_path)},
        git_dirs=lambda _: pytest.fail("git must not be queried when the env is set"),
    )
    assert root == tmp_path.resolve()


def test_resolver_refuses_outside_git_without_the_env(tmp_path: Path) -> None:
    """Counterexample: outside git the resolver used to return the working directory."""
    result = try_resolve_intelligence_repo_root(tmp_path, environ={}, git_dirs=lambda _: None)
    assert result.is_err
    assert result.unwrap_err().code == "INTELLIGENCE_ROOT_UNRESOLVED"
    with pytest.raises(IntelligenceRootUnresolvedError) as caught:
        resolve_intelligence_repo_root(tmp_path, environ={}, git_dirs=lambda _: None)
    assert caught.value.code == "INTELLIGENCE_ROOT_UNRESOLVED"


def test_cli_outside_git_without_the_env_refuses(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    from omega_engine_operating_system.adapters.intelligence_custody import (
        intelligence_root,
    )

    monkeypatch.delenv(INTELLIGENCE_ROOT_ENV, raising=False)
    monkeypatch.setattr(intelligence_root, "query_git_dirs", lambda _cwd: None)
    monkeypatch.chdir(tmp_path)
    inputs = _write_skill_inputs(tmp_path)
    assert main(_persist_args(inputs, "skill_run_nowhere")) == 2
    assert "INTELLIGENCE_ROOT_UNRESOLVED" in capsys.readouterr().err
    assert not (tmp_path / "_intelligence").exists()
    assert not (tmp_path / "_ic").exists()


def test_resolver_uses_the_main_checkout_top_level_from_a_nested_directory(tmp_path: Path) -> None:
    main_root = tmp_path / "main"
    nested = main_root / "omega_engine_atlas" / "coda_atlas" / "F004_papers" / "010_mub6"
    main_git = main_root / ".git"
    root = resolve_intelligence_repo_root(
        nested,
        environ={},
        git_dirs=lambda _: (main_git, main_git, main_root),
    )
    assert root == main_root


def test_resolver_maps_linked_worktree_to_main_checkout(tmp_path: Path) -> None:
    main_root = tmp_path / "main"
    worktree = tmp_path / "wt"
    common = main_root / ".git"
    root = resolve_intelligence_repo_root(
        worktree / "nested",
        environ={},
        git_dirs=lambda _: (common / "worktrees" / "wt", common, worktree),
    )
    assert root == main_root


@pytest.mark.skipif(shutil.which("git") is None, reason="git executable not available")
def test_resolver_finds_the_top_level_of_a_real_repository(tmp_path: Path) -> None:
    repo = tmp_path / "repo"
    nested = repo / "omega_engine_atlas" / "coda_atlas" / "F004_papers" / "010_mub6"
    nested.mkdir(parents=True)
    subprocess.run(["git", "init", "-q", str(repo)], check=True)
    assert resolve_intelligence_repo_root(nested, environ={}) == repo.resolve()


@pytest.mark.parametrize(
    "swarm_type",
    ["software-dev", "research-paper", "product-mgmt", "governing-councils", "thanatos"],
)
def test_cli_run_bout_with_swarm_type(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    swarm_type: str,
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "eval test",
            "--fixture",
            "--swarm-type",
            swarm_type,
            "--task-key",
            f"st_{swarm_type.replace('-', '_')}",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert f"swarm_type={swarm_type}" in out


@pytest.mark.parametrize(
    "alias",
    ["software-dev", "research-paper", "product-mgmt", "governing-councils", "thanatos"],
)
def test_cli_subcommand_aliases(
    monkeypatch: pytest.MonkeyPatch,
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    alias: str,
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            alias,
            "--objective",
            f"eval {alias}",
            "--fixture",
            "--task-key",
            f"alias_{alias.replace('-', '_')}",
        ]
    )
    assert exit_code == 0
    out = capsys.readouterr().out
    assert f"swarm_type={alias}" in out


def test_cli_run_bout_with_default_digest_archives_and_clears_active(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    exit_code = main(
        [
            "run-bout",
            "--objective",
            "auto digest bout",
            "--fixture",
            "--task-key",
            "bout_auto_digested",
        ]
    )
    assert exit_code == 0
    runs_dir = tmp_path / "_ic" / "woland" / "runs"
    assert not (runs_dir / "bout_auto_digested").exists()
    archive_manifest = (
        tmp_path / "_ic" / "nara" / "_archive" / "digested_runs" / "archive_manifest.json"
    )
    assert archive_manifest.is_file()
    manifest_data = json.loads(archive_manifest.read_text(encoding="utf-8"))
    assert len(manifest_data.get("archived_sources", {})) >= 1


def test_persist_run_with_default_digest_archives_and_clears_active(
    monkeypatch: pytest.MonkeyPatch, tmp_path: Path
) -> None:
    monkeypatch.chdir(tmp_path)
    inputs = _write_skill_inputs(tmp_path)
    args = _persist_args(inputs, "persist_auto_digested", digest=True)
    assert main(args) == 0
    runs_dir = tmp_path / "_ic" / "woland" / "runs"
    assert not (runs_dir / "persist_auto_digested").exists()
    archive_manifest = (
        tmp_path / "_ic" / "nara" / "_archive" / "digested_runs" / "archive_manifest.json"
    )
    assert archive_manifest.is_file()
    manifest_data = json.loads(archive_manifest.read_text(encoding="utf-8"))
    assert len(manifest_data.get("archived_sources", {})) >= 1
