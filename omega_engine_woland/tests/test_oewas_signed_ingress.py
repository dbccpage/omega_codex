"""A signed OEWAS decision reaches typed ingress only after fresh selection.

The generated key is fixture evidence, not a production approval or trust root.
AuthorityEffect: None.
"""

from __future__ import annotations

import json
import shutil
import subprocess
from dataclasses import FrozenInstanceError, replace
from pathlib import Path

import pytest
import yaml

from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
from omega_engine_operations.domain.rop.result import Err, Ok, Refusal
from omega_engine_woland.domain.instruction_ingress import instruction_request_digest
from omega_engine_woland.domain.models import WolandBoutRequestV1
from omega_engine_woland.infrastructure.native import DefaultNativeOperationPort
from omega_engine_woland.infrastructure.oewas_instruction_ingress import (
    OeopSourceRouteV01,
    SignedOeopInstructionIngress,
    workload_profile_digest,
)
from omega_engine_woland.use_cases.base_swarm.specializations import RESEARCH_PROFILE_V01
from omega_engine_woland.use_cases.bout_service import WolandSwarmService
from omega_engine.moscow.operads.application.woland_candidate_plan import (
    PlanNodeV01,
    compile_candidate_plan,
)
from omega_engine.moscow.operads.application.woland_instruction_admission import (
    source_snapshot_digest,
)
from omega_engine.moscow.operads.application.woland_task_selection import (
    WolandCandidateRouteV01,
    WolandTaskShapeV01,
    select_candidate_plan,
)
from omega_engine.moscow.operads.infrastructure.fs.woland_operand_source import (
    read_woland_operand_sources,
)


def _port(colour):
    return {
        "name": colour.lower(),
        "colour_id": colour,
        "schema_ref": f"schema:{colour.lower()}:v1",
        "schema_digest": "a" * 64,
        "validator_ref": f"validator:{colour.lower()}:v1",
        "validator_digest": "b" * 64,
    }


def _source(body):
    operand = {"operand_id": "test.item.clause", "kind": "instruction", "body": body}
    operation = {
        "operation_id": "test.item",
        "declaration": "Declared",
        "schema_binding": "Bound",
        "executor_binding": "Bound",
        "validation": "Validated",
        "admission": "Admitted",
        "schema_digest": "c" * 64,
        "executor_digest": "d" * 64,
        "inputs": [_port("Code")],
        "output": _port("Audit"),
        "operand_refs": ["test.item.clause"],
    }
    return (
        "```oewas.operand.v3\n"
        + yaml.safe_dump(operand, sort_keys=True)
        + "```\n\n```oewas.operation.v3\n"
        + yaml.safe_dump(operation, sort_keys=True)
        + "```\n"
    ).encode("utf-8")


def _signed_fixture(tmp_path, *, fixture_mode=True, request=None):
    ssh = shutil.which("ssh-keygen")
    if ssh is None:
        pytest.skip("OpenSSH signature verifier unavailable")
    repo = tmp_path / "repo"
    source = repo / "omega_engine_operads/catalog/operands/v1/test/item.md"
    source.parent.mkdir(parents=True)
    source.write_bytes(_source("Preserve exact checker evidence."))
    request = request or WolandBoutRequestV1(
        "Check evidence", "task_oewas_signed_ingress", fixture_mode=fixture_mode
    )
    docs = read_woland_operand_sources(repo, ("test/item.md",))
    root = PlanNodeV01("test.item")
    plan = compile_candidate_plan(docs, root).unwrap()
    task = WolandTaskShapeV01(
        instruction_request_digest(request),
        RESEARCH_PROFILE_V01.specialization_id,
        workload_profile_digest(RESEARCH_PROFILE_V01),
        "coding",
        plan.inputs,
        plan.output,
    )
    route = WolandCandidateRouteV01(
        "route.test_item",
        task.workload_profile_id,
        task.workload_profile_digest,
        task.domain_id,
        docs,
        root,
    )
    selected = select_candidate_plan(task, (route,)).unwrap()
    manifest = {
        "schema_version": "oewas.woland.instruction_admission.v0.1",
        "decision": "APPROVE",
        "reviewer_identity": "human.test",
        "authority_effect": "None",
        "request_digest": task.request_digest,
        "task_shape_digest": selected.task_shape_digest,
        "workload_profile_id": task.workload_profile_id,
        "workload_profile_digest": task.workload_profile_digest,
        "domain_id": task.domain_id,
        "selection_digest": selected.selection_digest,
        "route_id": selected.route_id,
        "plan_digest": selected.plan.plan_digest,
        "source_snapshot_digest": source_snapshot_digest(selected),
    }
    manifest_path = tmp_path / "manifest.json"
    manifest_path.write_bytes(
        (
            json.dumps(manifest, sort_keys=True, separators=(",", ":"), ensure_ascii=True) + "\n"
        ).encode("ascii")
    )
    key_path = tmp_path / "fixture_key"
    subprocess.run(
        [ssh, "-q", "-t", "ed25519", "-N", "", "-f", str(key_path)],
        capture_output=True,
        check=True,
        timeout=10,
    )
    subprocess.run(
        [
            ssh,
            "-Y",
            "sign",
            "-f",
            str(key_path),
            "-n",
            "oewas-woland-instruction-v0.1",
            str(manifest_path),
        ],
        capture_output=True,
        check=True,
        timeout=10,
    )
    trust_root = tmp_path / "allowed_signers"
    trust_root.write_text(
        "human.test " + (tmp_path / "fixture_key.pub").read_text(encoding="ascii"),
        encoding="ascii",
    )
    ingress = SignedOeopInstructionIngress(
        repo_root=repo,
        workload_profile=RESEARCH_PROFILE_V01,
        domain_id="coding",
        route_specs=(
            OeopSourceRouteV01(
                route.route_id,
                route.workload_profile_id,
                route.workload_profile_digest,
                route.domain_id,
                ("test/item.md",),
                root,
            ),
        ),
        task_shape=task,
        manifest_path=manifest_path,
        signature_path=tmp_path / "manifest.json.sig",
        allowed_signers_path=trust_root,
        ssh_keygen=ssh,
    )
    return ingress, request, source, plan


def test_signed_ingress_recompiles_source_and_returns_canonical_transport(tmp_path):
    ingress, request, source, plan = _signed_fixture(tmp_path)
    result = ingress.pre_dispatch(request)
    assert result.is_ok, result
    receipt = result.unwrap()
    assert receipt.plan_digest == plan.plan_digest
    assert receipt.native_instruction_plan()["ordered_operand_bodies"] == list(
        plan.ordered_operand_bodies
    )
    assert receipt.plan_payload == json.dumps(
        receipt.native_instruction_plan(),
        sort_keys=True,
        separators=(",", ":"),
        ensure_ascii=True,
    ).encode("ascii")

    source.write_bytes(_source("Changed checker instruction."))
    changed = ingress.pre_dispatch(request)
    assert changed.is_err
    assert changed.unwrap_err().code == "OEWAS_PLAN_OR_SCOPE_MISMATCH"


def test_actual_native_admission_refuses_removed_source_then_exact_restore_recovers(tmp_path):
    assert shutil.which("ssh-keygen"), "OpenSSH signature verifier is required"
    ingress, request, source, _ = _signed_fixture(tmp_path, fixture_mode=False)
    original = source.read_bytes()
    receipt = ingress.pre_dispatch(request).unwrap()
    admission = ingress.native_admission(request).unwrap()
    payload = {
        "task_key": request.task_key,
        "objective": request.objective,
        "repo_root": str(ingress.repo_root),
        "woland_output_dir": str(ingress.repo_root / "_ic/woland"),
        "resources_root": str(Path(__file__).resolve().parents[2]),
        "ledger_path": str(tmp_path / "never-written.jsonl"),
        "bout_id": "test-only-retirement",
        "config_path": str(tmp_path / "never-read-routing.yaml"),
        "live": True,
        "max_rounds": request.max_rounds,
        "compute_budget": request.compute_budget,
        "swarm_type": request.swarm_type.value,
        "carrier_context": request.carrier_context,
        "ablation_flags": request.ablation_flags,
        "request_external_admission": request.request_external_admission,
        "instruction_plan": receipt.native_instruction_plan(),
        "instruction_admission": admission,
        "inherit_environment": False,
    }

    def native_refusal():
        envelope = RustSymbolGameHost().invoke_runtime("woland_bout", payload).unwrap()
        assert envelope["success"] is True
        result = envelope["result"]
        assert result["outcome"] is None
        refusal = result["refusal"]
        assert type(refusal) is dict
        return refusal["code"] + ": " + refusal["message"]

    # The signed fixture deliberately lacks live-execution settings. Reaching
    # that next refusal proves signature/source verification ran without IO to a provider.
    healthy = native_refusal()
    assert "WOLAND_REQUEST_INVALID" in healthy
    assert "signed live execution settings required" in healthy
    source.unlink()
    assert ingress.pre_dispatch(request).unwrap_err().code == "OEWAS_SOURCE_UNAVAILABLE"
    assert "NATIVE_INSTRUCTION_ADMISSION_INVALID" in native_refusal()
    source.write_bytes(original)
    assert source.read_bytes() == original
    assert ingress.pre_dispatch(request).unwrap().plan_digest == receipt.plan_digest
    assert native_refusal() == healthy
    assert not (tmp_path / "never-written.jsonl").exists()
    assert not (ingress.repo_root / "_ic").exists()


def test_signed_ingress_refuses_stale_request_and_repository_trust_root(tmp_path):
    ingress, request, _source_path, _plan = _signed_fixture(tmp_path)
    changed = ingress.pre_dispatch(replace(request, objective="Different objective"))
    assert changed.is_err
    assert changed.unwrap_err().code == "OEWAS_TASK_BINDING_INVALID"

    trust_inside_repo = ingress.repo_root / "allowed_signers"
    trust_inside_repo.write_bytes(ingress.allowed_signers_path.read_bytes())
    untrusted = replace(ingress, allowed_signers_path=trust_inside_repo).pre_dispatch(request)
    assert untrusted.is_err
    assert untrusted.unwrap_err().code == "OEWAS_TRUST_ROOT_NOT_EXTERNAL"


def test_signed_ingress_refuses_profile_claim_and_route_widening(tmp_path):
    ingress, request, _source_path, _plan = _signed_fixture(tmp_path)
    changed_task = replace(ingress.task_shape, workload_profile_digest="sha256:" + "f" * 64)
    changed = replace(ingress, task_shape=changed_task).pre_dispatch(request)
    assert changed.is_err
    assert changed.unwrap_err().code == "OEWAS_TASK_BINDING_INVALID"

    changed_routes = (replace(ingress.route_specs[0], domain_id="other_domain"),)
    changed = replace(ingress, route_specs=changed_routes).pre_dispatch(request)
    assert changed.is_err
    assert changed.unwrap_err().code == "OEWAS_CONFIG_INVALID"


def test_signed_ingress_refuses_mismatched_native_profile_receipt(tmp_path, monkeypatch):
    ingress, request, _source_path, _plan = _signed_fixture(tmp_path)
    monkeypatch.setattr(
        "omega_engine_woland.infrastructure.oewas_instruction_ingress.check_specialization",
        lambda _profile: Ok({"specialization_id": "woland.other", "authority_effect": "None"}),
    )
    result = ingress.pre_dispatch(request)
    assert result.is_err
    assert result.unwrap_err().code == "OEWAS_PROFILE_NATIVE_REFUSED"


def test_signed_ingress_configuration_is_immutable(tmp_path):
    ingress, request, _source_path, _plan = _signed_fixture(tmp_path)
    with pytest.raises(FrozenInstanceError):
        ingress.domain_id = "different"
    relative_trust = replace(ingress, allowed_signers_path="allowed_signers")
    result = relative_trust.pre_dispatch(request)
    assert result.is_err
    assert result.unwrap_err().code == "OEWAS_CONFIG_INVALID"


def test_signed_ingress_refuses_oversized_manifest_before_signature(tmp_path):
    ingress, request, _source_path, _plan = _signed_fixture(tmp_path)
    ingress.manifest_path.write_bytes(b"x" * 8193)
    result = ingress.pre_dispatch(request)
    assert result.is_err
    assert result.unwrap_err().code == "OEWAS_MANIFEST_SIZE_INVALID"


def test_signed_ingress_passes_exact_plan_to_fixture_service_native_port(tmp_path):
    ingress, request, _source_path, plan = _signed_fixture(tmp_path)

    class NativeProbe:
        received = None
        residuals = ()

        def execute_bout(self, _request, **kwargs):
            self.received = kwargs["instruction_plan"]
            return Err(
                Refusal(
                    "FIXTURE_BOUNDARY_REACHED",
                    "probe",
                    "test",
                    (("refusal_bundle", str(tmp_path)),),
                )
            )

    native = NativeProbe()
    service = WolandSwarmService(
        repo_root=ingress.repo_root,
        native_execution=native,
        instruction_ingress=ingress,
        native_support=DefaultNativeOperationPort(),
    )
    result = service.execute_bout(request)
    assert result.is_err
    assert result.unwrap_err().code == "FIXTURE_BOUNDARY_REACHED"
    assert native.received["ordered_operand_bodies"] == list(plan.ordered_operand_bodies)
    assert native.received["plan_digest"] == plan.plan_digest


@pytest.mark.parametrize("tamper", (False, True))
def test_signed_live_ingress_runs_real_native_gate_before_executor(tmp_path, tamper):
    import hashlib
    import os
    from pathlib import Path

    from omega_engine_woland.infrastructure.estates.oewas_native_anti_skill import (
        load_native_anti_skill_gate,
    )

    # Missing verification tooling is an explicit failed prerequisite for this control.
    assert shutil.which("ssh-keygen"), "OpenSSH signature verifier is required"
    ingress, request, source, plan = _signed_fixture(tmp_path, fixture_mode=False)
    binary = Path(os.environ["OMEGA_SYMBOL_GAME_HOST"])
    gate = load_native_anti_skill_gate(
        binary, hashlib.sha256(binary.read_bytes()).hexdigest()
    ).unwrap()
    observed = []

    class NativeProbe:
        residuals = ()

        def execute_bout(self, received_request, **kwargs):
            observed.append((received_request, kwargs["instruction_plan"]))
            return Err(Refusal("OFFLINE_EXECUTOR_BOUNDARY", "no provider invoked", "test"))

    if tamper:
        source.write_bytes(_source("Mutated after signed admission."))
    service = WolandSwarmService(
        repo_root=ingress.repo_root,
        native_execution=NativeProbe(),
        instruction_ingress=ingress,
        anti_skill_gate=gate,
        native_support=DefaultNativeOperationPort(),
    )
    result = service.execute_bout(request)
    assert result.is_err
    if tamper:
        assert observed == []
        assert result.unwrap_err().code == "OEWAS_PLAN_OR_SCOPE_MISMATCH"
    else:
        assert result.unwrap_err().code == "OFFLINE_EXECUTOR_BOUNDARY"
        assert len(observed) == 1
        assert observed[0][0] == request
        assert observed[0][1]["plan_digest"] == plan.plan_digest
        assert observed[0][1]["ordered_operand_bodies"] == list(plan.ordered_operand_bodies)
