"""Native production composition and captured-artifact custody. AuthorityEffect: None."""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

from omega_engine.moscow.operads.application.woland_instruction_admission import (
    ordered_bodies_digest,
)
from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.instruction_ingress import (
    InstructionIngressReceiptV1,
    instruction_request_digest,
)
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.native_bout import run_native_bout
from omega_engine_woland.runtime import build_woland_service
from omega_engine_woland.use_cases.skill_run_persistence import persist_skill_run


def test_direct_live_native_call_refuses_before_routing_credentials_or_output(tmp_path):
    result = run_native_bout(
        "direct_live_unadmitted", "Check the manifest",
        repo_root=tmp_path,
        ledger_path=tmp_path / "calls.jsonl",
        bout_id="unadmitted",
        live=True,
        config_path=tmp_path / "missing-routing.yaml",
        environ={},
    )
    assert result.is_err
    assert result.unwrap_err().code == "NATIVE_INSTRUCTION_PLAN_UNBOUND"
    assert not (tmp_path / "calls.jsonl").exists()
    assert not (tmp_path / "_intelligence").exists()


def _fixture_instruction_plan() -> dict:
    body = "Do not promote a missing checker to a pass."
    sources = [[
        "omega_engine_operads/catalog/operands/v1/test/checker.md",
        "sha256:" + "a" * 64,
    ]]
    snapshot = (json.dumps(
        {"schema": "oewas.woland.source_snapshot.v0.1", "sources": sources},
        sort_keys=True, separators=(",", ":"), ensure_ascii=True,
    ) + "\n").encode("ascii")
    plan = {
        "schema_version": "oewas.woland.instruction_plan_transport.v0.1",
        "manifest_digest": "sha256:" + "b" * 64,
        "selection_digest": "sha256:" + "c" * 64,
        "plan_digest": "sha256:" + "d" * 64,
        "source_snapshot_digest": "sha256:" + hashlib.sha256(snapshot).hexdigest(),
        "ordered_bodies_digest": ordered_bodies_digest((body,)),
        "ordered_operand_bodies": [body],
        "source_digests": sources,
        "operation_ids": ["test.checker"],
        "instruction_bytes": len(body.encode("utf-8")),
        "authority_effect": "None",
    }
    return plan


def test_fixture_instruction_plan_is_consumed_and_persisted_exactly(tmp_path):
    plan = _fixture_instruction_plan()
    body = plan["ordered_operand_bodies"][0]
    result = run_native_bout(
        "fixture_plan_transport", "Check the manifest", repo_root=tmp_path,
        ledger_path=tmp_path / "calls.jsonl", bout_id="fixture_plan",
        instruction_plan=plan,
    )
    assert result.is_ok, result
    folder = Path(result.unwrap().receipt_path).parent
    receipt = json.loads((folder / "receipt.json").read_text(encoding="utf-8"))
    summary = json.loads((folder / "summary.json").read_text(encoding="utf-8"))
    assert receipt["instruction_plan_digest"] == plan["plan_digest"]
    assert receipt["instruction_manifest_digest"] == plan["manifest_digest"]
    assert receipt["ordered_bodies_digest"] == plan["ordered_bodies_digest"]
    assert summary["instruction_plan"]["ordered_operand_bodies"] == [body]
    assert any(body in turn["prompt_text"] for turn in summary["seat_turns"])

    tampered = {**plan, "ordered_operand_bodies": [body + " changed"]}
    invalid_root = tmp_path / "tampered"
    refused = run_native_bout(
        "fixture_plan_tampered", "Check the manifest", repo_root=invalid_root,
        ledger_path=invalid_root / "calls.jsonl", bout_id="tampered",
        instruction_plan=tampered,
    )
    assert refused.is_err
    assert refused.unwrap_err().code == "INSTRUCTION_PLAN_TRANSPORT_INVALID"
    assert not invalid_root.exists()


def test_fixture_service_forwards_canonical_plan_to_native_custody(tmp_path):
    plan = _fixture_instruction_plan()

    class FixtureIngress:
        def pre_dispatch(self, request):
            return Ok(InstructionIngressReceiptV1(
                request_digest=instruction_request_digest(request),
                plan_digest=plan["plan_digest"],
                source_snapshot_digest=plan["source_snapshot_digest"],
                admission_receipt_id=plan["manifest_digest"],
                verifier_id="test.fixture_only",
                plan_payload=json.dumps(
                    plan, sort_keys=True, separators=(",", ":"), ensure_ascii=True,
                ).encode("ascii"),
            ))

    service = build_woland_service(tmp_path, instruction_ingress=FixtureIngress())
    result = service.execute_bout(WolandBoutRequestV1(
        "Check the manifest", "fixture_service_plan",
    ))
    assert result.is_ok, result
    folder = Path(result.unwrap().receipt_path).parent
    receipt = json.loads((folder / "receipt.json").read_text(encoding="utf-8"))
    summary = json.loads((folder / "summary.json").read_text(encoding="utf-8"))
    assert receipt["instruction_plan_digest"] == plan["plan_digest"]
    assert summary["instruction_plan"]["ordered_operand_bodies"] == plan["ordered_operand_bodies"]
    assert any(
        plan["ordered_operand_bodies"][0] in turn["prompt_text"]
        for turn in summary["seat_turns"]
    )


def test_default_service_runs_native_and_keeps_learning_failure_separate(tmp_path, monkeypatch):
    class Learning:
        def completed(self, directory, *, outcome):
            folder = Path(directory)
            receipt = json.loads((folder / "receipt.json").read_bytes())
            for name, field in (("ddc.jsonl", "ddc_sha256"), ("uts.jsonl", "uts_sha256")):
                assert hashlib.sha256((folder / name).read_bytes()).hexdigest() == receipt[field]
            raise OSError("learning store unavailable")

    service = build_woland_service(tmp_path, learning_completion=Learning())
    assert service.native_execution is not None
    assert not hasattr(service, "runtime_factory")
    assert not hasattr(service, "profile_loader")
    native_execute = service.native_execution.execute_bout
    executed = []

    def execute_native(request, **kwargs):
        executed.append(request)
        return native_execute(request, **kwargs)

    monkeypatch.setattr(service.native_execution, "execute_bout", execute_native)
    result = service.execute_bout(
        WolandBoutRequestV1(
            "Check the manifest",
            "native_service",
            carrier_context={
                "nodes": [0, 1],
                "edges": [(0, 1)],
                "cochains": {(0, 1): Fraction(0)},
            },
        )
    )
    assert result.is_ok, result
    assert len(executed) == 1 and executed[0].task_key == "native_service"
    assert result.value.is_check_passed is False
    assert service.learning_error == "OSError: learning store unavailable"
    assert service.learning_residuals[-1].code == "LEARNING_CAPTURE_FAILED"
    journal = tmp_path / "_ic/woland/bout_journal.jsonl"
    entries = [json.loads(line) for line in journal.read_text().splitlines()]
    terminal = [entry for entry in entries if entry["kind"] == "BOUT_TERMINAL"]
    assert len(terminal) == 1
    assert dict(terminal[0]["detail"])["terminal_status"] == "COMPLETED"


def test_native_skill_writer_preserves_a_capture_larger_than_the_ipc_envelope(tmp_path):
    novella = "Captured reply: " + "λ" * 40_000 + "\n"
    result = persist_skill_run(
        tmp_path,
        task_key="large_capture",
        objective="Preserve the captured reply",
        verdict="OPEN_RESIDUAL",
        source="skill",
        novella_md=novella,
        created_utc="2026-10-05T00:00:00Z",
        dda_steps=[{"letter": "C"}],
        native_support=DefaultNativeOperationPort(),
    )
    assert result.is_ok, result
    summary = json.loads((result.value / "summary.json").read_bytes())
    assert summary["submitted_narrative"].encode("utf-8") == novella.encode("utf-8")
    assert novella.encode("utf-8") in (result.value / "uns.md").read_bytes()
    receipt = json.loads((result.value / "receipt.json").read_text())
    for name, field in (("uns.md", "uns_sha256"), ("ddc.jsonl", "ddc_sha256"),
                        ("uts.jsonl", "uts_sha256"), ("summary.json", "summary_sha256")):
        assert hashlib.sha256((result.value / name).read_bytes()).hexdigest() == receipt[field]
