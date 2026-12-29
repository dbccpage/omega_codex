"""Actual regressions: unbound evaluators, damaged custody, and effectful dry-runs."""

import hashlib
import json
import os
import uuid
from pathlib import Path

import pytest

from omega_engine.moscow.operads.domain.ddc_execution.entities import OperadMorphism
from omega_engine.moscow.operads.domain.ddc_execution.evaluator_descriptor import EvaluatorDescriptor
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import digest
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import TRACE_PENDING_NAME
from omega_engine.moscow.operads.domain.ddc_execution.trace_request import TraceRequest
from omega_engine.moscow.operads.domain.ddc_execution.input_snapshot import InputSnapshot
from omega_engine.moscow.operads.domain.ddc_execution.execution import (
    EvaluationOutcome,
    ExecutionPlan,
)
from omega_engine.moscow.operads.domain.ddc_execution.value_objects import (
    ArtifactOutput,
    ExecutionRunRecord,
)
from omega_engine_operations.domain.rop.result import Ok
from omega_engine.moscow.operads.infrastructure.ddc_execution import (
    trace_files,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.file_trace_registration import (
    FileTraceRegistration,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.runtime import (
    build_meta_operad_engine,
)
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_storage import (
    FileTraceStorage,
)

SKILL = "meta-ddc-dag-emitter"
SIGNATURE = "(Receipt) -> Diagram"
SOURCE = digest(b"fixture-source")
DESCRIPTOR = EvaluatorDescriptor(digest(b"fixture-evaluator"), digest(b"fixture-config"), SOURCE)


def _provision(root: Path):
    for host in (".agents", ".claude", ".codex"):
        (root / host / "skills" / SKILL).mkdir(parents=True)
    (root / "omega_engine_operads" / "registry").mkdir()
    assert FileTraceRegistration(root).establish_cutover({}).is_ok
    store = FileTraceStorage(root)
    trace_id = store.register_trace(SKILL, SIGNATURE, SOURCE).unwrap()
    assert store.initialize_trace(SKILL, trace_id).is_ok
    return store, trace_id


@pytest.fixture
def configured_root(tmp_path: Path) -> Path:
    directory = tmp_path / "omega_engine_operads/skill_operad/json"
    directory.mkdir(parents=True)
    (directory / "operad_signature.json").write_text(
        json.dumps(
            {
                "operations": [
                    {
                        "skill_id": SKILL,
                        "arity": 1,
                        "source_colours": ["Receipt"],
                        "target_colour": "Diagram",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    (directory / "agent_capability_slices.json").write_text(
        json.dumps({"agents": {"fixture": {"licensed_skills": [SKILL]}}}), encoding="utf-8"
    )
    return tmp_path


class ForbiddenEvaluator:
    called = False

    def describe(self, skill_id):
        return Ok(DESCRIPTOR)

    def evaluate(self, *args, **kwargs):
        self.called = True
        raise AssertionError("unexpected evaluator effect")


def test_dry_run_produces_only_plan_and_no_artifacts(configured_root: Path) -> None:
    engine = build_meta_operad_engine(configured_root)
    evaluator = ForbiddenEvaluator()
    engine.evaluator = evaluator
    before = {
        path.relative_to(configured_root): path.read_bytes()
        for path in configured_root.rglob("*")
        if path.is_file()
    }
    result = engine.execute_morphism(SKILL, ["receipt.json"], agent_id="fixture", dry_run=True)
    after = {
        path.relative_to(configured_root): path.read_bytes()
        for path in configured_root.rglob("*")
        if path.is_file()
    }
    assert result.is_ok
    assert isinstance(result.unwrap(), ExecutionPlan)
    assert result.unwrap().status == "DRY_RUN_PLAN"
    assert not evaluator.called
    assert before == after


def test_unbound_and_unknown_operations_cannot_mint_pass(configured_root: Path) -> None:
    engine = build_meta_operad_engine(configured_root)
    unbound = engine.execute_morphism(SKILL, ["receipt.json"], agent_id="fixture")
    unknown = engine.execute_morphism("operation_does_not_exist", [], dry_run=True)
    assert unbound.is_err
    assert unbound.error.code == "NOT_EXECUTABLE"
    assert unknown.is_err
    assert unknown.error.code == "UNKNOWN_MORPHISM"
    assert not (configured_root / "runs").exists()


@pytest.mark.parametrize("damage", ["missing", "malformed"])
def test_capability_custody_refuses_before_evaluation(configured_root: Path, damage: str) -> None:
    path = configured_root / "omega_engine_operads/skill_operad/json/agent_capability_slices.json"
    if damage == "missing":
        path.unlink()
    else:
        path.write_text('{"agents": []}', encoding="utf-8")
    engine = build_meta_operad_engine(configured_root)
    evaluator = ForbiddenEvaluator()
    engine.evaluator = evaluator
    result = engine.execute_morphism(SKILL, ["receipt.json"], agent_id="fixture")
    assert result.is_err
    assert result.error.code in ("OPERAD_REGISTRY_UNAVAILABLE", "OPERAD_REGISTRY_INVALID")
    assert not evaluator.called


@pytest.mark.parametrize("damage", ["missing", "malformed", "forged_pass", "wrong_signature"])
def test_trace_custody_refuses_before_evaluation(configured_root: Path, damage: str) -> None:
    _provision(configured_root)
    trace = configured_root / ".agents/skills" / SKILL / "evidence_trace.json"
    if damage == "missing":
        trace.unlink()
    else:
        data = {
            "schema": "omega.operad.evidence_trace.v1",
            "skill_name": SKILL,
            "signature": "(Receipt) -> Diagram",
            "authority_effect": "None",
            "runs": [],
            "total_runs": 0,
            "contractive_runs": 0,
            "required_contractive_runs": 3,
            "residual_evidence_bar_satisfied": False,
        }
        if damage == "malformed":
            data = {"runs": []}
        elif damage == "forged_pass":
            data.update(total_runs=3, contractive_runs=3, residual_evidence_bar_satisfied=True)
        else:
            data["signature"] = "(Code) -> Receipt"
        trace.write_text(json.dumps(data), encoding="utf-8")
    engine = build_meta_operad_engine(configured_root)
    evaluator = ForbiddenEvaluator()
    engine.evaluator = evaluator
    result = engine.execute_morphism(
        SKILL, ["receipt.json"], agent_id="fixture", operation_id=str(uuid.uuid4())
    )
    assert result.is_err
    assert result.error.code in ("TRACE_EVIDENCE_LOST", "TRACE_INVALID")
    assert not evaluator.called


def _ledger(root: Path, hosts: tuple[str, ...]) -> bytes:
    payload = {
        "schema": "omega.operad.evidence_trace.v1",
        "skill_name": SKILL,
        "signature": "(Receipt) -> Diagram",
        "authority_effect": "None",
        "runs": [],
        "total_runs": 0,
        "contractive_runs": 0,
        "required_contractive_runs": 3,
        "residual_evidence_bar_satisfied": False,
    }
    encoded = (json.dumps(payload) + "\n").encode("utf-8")
    for host in hosts:
        path = root / host / "skills" / SKILL / "evidence_trace.json"
        path.parent.mkdir(parents=True)
        path.write_bytes(encoded)
    return encoded


def test_valid_ledger_without_mirror_directories_refuses_before_evaluation(
    configured_root: Path,
) -> None:
    _ledger(configured_root, (".agents",))
    engine = build_meta_operad_engine(configured_root)
    evaluator = ForbiddenEvaluator()
    engine.evaluator = evaluator
    result = engine.execute_morphism(
        SKILL, ["receipt.json"], agent_id="fixture", operation_id=str(uuid.uuid4())
    )
    assert result.is_err
    assert result.error.code == "TRACE_EVIDENCE_LOST"
    assert not evaluator.called


def test_partial_host_replace_leaves_commit_for_forward_recovery(
    configured_root: Path, monkeypatch: pytest.MonkeyPatch
) -> None:
    hosts = (".agents", ".claude", ".codex")
    store, trace_id = _provision(configured_root)
    item = TraceRequest(
        trace_id,
        str(uuid.uuid4()),
        SKILL,
        "fixture",
        SIGNATURE,
        DESCRIPTOR,
        (InputSnapshot("receipt.json", b"receipt.json"),),
    )
    grant = store.reserve(item).unwrap().grant
    assert grant.consume().is_ok
    calls = {"count": 0}
    real_replace = os.replace

    def fail_on_second(source: str, destination: str) -> None:
        calls["count"] += 1
        if calls["count"] == 2:
            raise OSError("injected mirror replace failure")
        real_replace(source, destination)

    monkeypatch.setattr(trace_files.os, "replace", fail_on_second)
    record = ExecutionRunRecord(
        "2026-10-05T00:00:00+00:00",
        SKILL,
        ("Receipt",),
        "Diagram",
        ("receipt.json",),
        ArtifactOutput("out.json", "a" * 64),
        1,
        0,
        -1,
        True,
        0,
    )
    result = store.append_run(grant, record)
    assert result.is_err and result.error.code == "TRACE_COMMIT_PENDING"
    pending = configured_root / ".agents/skills" / SKILL / TRACE_PENDING_NAME
    assert pending.exists()
    monkeypatch.undo()
    recovered = store.status(SKILL, trace_id, item.operation_id).unwrap()
    assert recovered.state == "COMMITTED" and recovered.report.total_runs == 1
    assert not pending.exists()
    bodies = []
    for host in hosts:
        directory = configured_root / host / "skills" / SKILL
        bodies.append((directory / "evidence_trace.json").read_bytes())
    assert len(set(bodies)) == 1


class RecordingEvaluator:
    def __init__(self, digest: str) -> None:
        self.digest = digest
        self.called = False

    def describe(self, skill_id: str):
        return Ok(DESCRIPTOR)

    def evaluate(
        self, skill_id: str, inputs, output_hint: str | None = None, *, history=None
    ) -> Ok:
        self.called = True
        return Ok(EvaluationOutcome(2, 1, "out.json", self.digest, 0))


def test_successful_append_writes_the_same_ledger_to_every_host(configured_root: Path) -> None:
    hosts = (".agents", ".claude", ".codex")
    _provision(configured_root)
    body = b"observed-artifact"
    digest = hashlib.sha256(body).hexdigest()
    (configured_root / "out.json").write_bytes(body)
    engine = build_meta_operad_engine(configured_root)
    evaluator = RecordingEvaluator(digest)
    engine.evaluator = evaluator
    result = engine.execute_morphism(
        SKILL, ["receipt.json"], agent_id="fixture", operation_id=str(uuid.uuid4())
    )
    assert result.is_ok
    assert evaluator.called
    bodies = [
        (configured_root / host / "skills" / SKILL / "evidence_trace.json").read_bytes()
        for host in hosts
    ]
    assert len(set(bodies)) == 1
    reloaded = FileTraceStorage(configured_root).load_trace(SKILL).unwrap()
    assert reloaded.total_runs == 1
    assert reloaded.runs[0].contractive
    assert reloaded.runs[0].residual_delta == -1


def test_zero_residual_change_does_not_count_as_contraction(configured_root: Path) -> None:
    operation = build_meta_operad_engine(configured_root).resolve_operation(SKILL).unwrap()
    morphism = OperadMorphism(operation)
    record = morphism.complete_run(
        ["receipt.json"], "out.json", "a" * 64, 0, 0, 0, timestamp="2026-10-05T00:00:00+00:00"
    ).unwrap()
    assert not record.contractive
    assert record.residual_delta == 0


def test_actual_meta_skill_runner_reports_not_executable_from_current_registry():
    import subprocess
    import sys
    from omega_engine.moscow.operads.infrastructure.ddc_execution.runtime import find_repo_root

    root = find_repo_root()
    script = root / ".agents/skills/meta-goo-proof-to-audit-verifier/scripts/execute.py"
    result = subprocess.run(
        [sys.executable, str(script)], cwd=root, capture_output=True, text=True, timeout=30
    )
    assert result.returncode != 0
    assert "NOT_EXECUTABLE" in result.stdout + result.stderr
    assert "OPERAD_REGISTRY_INVALID" not in result.stdout + result.stderr


def test_empty_agent_registry_is_not_execution_authority(configured_root):
    path = configured_root / "omega_engine_operads/skill_operad/json/agent_capability_slices.json"
    path.write_text('{"agents": {}}', encoding="utf8")
    engine = build_meta_operad_engine(configured_root)
    unavailable = engine.execute_morphism(SKILL, [])
    assert unavailable.error.code == "NOT_EXECUTABLE"
    evaluator = ForbiddenEvaluator()
    engine.evaluator = evaluator
    for agent in (None, "unknown"):
        result = engine.execute_morphism(SKILL, ["receipt.json"], agent_id=agent)
        assert result.error.code == "PERMISSION_DENIED"
    assert not evaluator.called


def test_cli_status_returns_record_without_evaluator_or_old_artifact(configured_root, capsys):
    from omega_engine.moscow.operads.frontend.cli.meta_operad_cli import main

    _, trace_id = _provision(configured_root)
    body = b"observed-artifact"
    (configured_root / "out.json").write_bytes(body)
    engine = build_meta_operad_engine(configured_root)
    engine.evaluator = RecordingEvaluator(hashlib.sha256(body).hexdigest())
    operation_id = str(uuid.uuid4())
    assert engine.execute_morphism(
        SKILL, ["receipt.json"], agent_id="fixture", operation_id=operation_id
    ).is_ok
    (configured_root / "out.json").unlink()
    assert (
        main(
            [
                SKILL,
                "--repo-root",
                str(configured_root),
                "--trace-action",
                "status",
                "--trace-id",
                trace_id,
                "--operation-id",
                operation_id,
                "--agent",
                "fixture",
            ]
        )
        == 0
    )
    payload = json.loads(capsys.readouterr().out.splitlines()[0])
    assert payload["state"] == "COMMITTED" and payload["run_index"] == 0
    assert payload["record"]["inputs"] == ["receipt.json"]
    assert payload["report"]["total_runs"] == 1 and payload["run_digest"].startswith("sha256:")


@pytest.mark.parametrize("bad_equivariant", ["false", "true", 0, 1, None, []])
def test_registry_refuses_non_boolean_equivariant_and_accepts_exact_booleans(
    configured_root: Path, bad_equivariant: object
) -> None:
    from omega_engine.moscow.operads.infrastructure.ddc_execution.registry import FileOperadRegistry

    sig_path = configured_root / "omega_engine_operads/skill_operad/json/operad_signature.json"
    sig_path.write_text(
        json.dumps(
            {
                "operations": [
                    {
                        "skill_id": SKILL,
                        "arity": 1,
                        "source_colours": ["Receipt"],
                        "target_colour": "Diagram",
                        "equivariant": bad_equivariant,
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    registry = FileOperadRegistry(configured_root)
    res = registry.resolve_operation(SKILL)
    assert res.is_err
    assert res.error.code == "OPERAD_REGISTRY_INVALID"
    assert "equivariant" in res.error.message

    for exact_bool in (False, True):
        sig_path.write_text(
            json.dumps(
                {
                    "operations": [
                        {
                            "skill_id": SKILL,
                            "arity": 1,
                            "source_colours": ["Receipt"],
                            "target_colour": "Diagram",
                            "equivariant": exact_bool,
                        }
                    ]
                }
            ),
            encoding="utf-8",
        )
        ok_res = registry.resolve_operation(SKILL)
        assert ok_res.is_ok
        assert ok_res.unwrap().equivariant is exact_bool


def test_registry_refuses_boolean_arity_and_duplicate_json_keys(configured_root: Path) -> None:
    from omega_engine.moscow.operads.infrastructure.ddc_execution.registry import FileOperadRegistry

    sig_path = configured_root / "omega_engine_operads/skill_operad/json/operad_signature.json"
    sig_path.write_text(
        json.dumps(
            {
                "operations": [
                    {
                        "skill_id": SKILL,
                        "arity": True,
                        "source_colours": ["Receipt"],
                        "target_colour": "Diagram",
                    }
                ]
            }
        ),
        encoding="utf-8",
    )
    registry = FileOperadRegistry(configured_root)
    bool_arity = registry.resolve_operation(SKILL)
    assert bool_arity.is_err
    assert bool_arity.error.code == "OPERAD_REGISTRY_INVALID"

    sig_path.write_text(
        '{"operations": [{"skill_id": "' + SKILL + '", "arity": 1, "source_colours": ["Receipt"], "target_colour": "Diagram", "equivariant": true, "equivariant": false}]}',
        encoding="utf-8",
    )
    dup_key = registry.resolve_operation(SKILL)
    assert dup_key.is_err
    assert dup_key.error.code == "OPERAD_REGISTRY_INVALID"
    assert "'equivariant'" in dup_key.error.message
