"""Public graph composition with existing typed ports and synthetic paid-route wire."""

import json
import sys
from dataclasses import replace
from pathlib import Path
from types import ModuleType

import pytest

from omega_engine_operations.domain.rop.result import Ok
from omega_engine_woland.domain.estate_ports import AntiSkillDecisionV1
from omega_engine_woland.entrypoints.cli import main
from omega_engine_woland.tests.test_graph_pfp_boundary import configured, task
from omega_engine_woland.tests.test_ingress_ordering import bound_instruction_receipt


@pytest.mark.parametrize("fault", [None, "unknown_cost"])
def test_cli_admitted_graph_route_keeps_actual_outcome_and_zero_send_replay(
    tmp_path, monkeypatch, capsys, fault
):
    from omega_engine_woland.infrastructure.providers.adapters.graph_task_adapter import (
        graph_instruction_request,
    )

    declared = replace(task(), critique_rounds=0)
    task_path = tmp_path / "task.json"
    task_path.write_bytes(declared.to_bytes())
    _, gateway, calls, _ = configured(
        tmp_path, fault=fault, answer=declared.candidate_bytes(declared.repair_catalog[1]).decode()
    )
    request = graph_instruction_request(declared, "repair", "openrouter", "vendor/model")
    receipt = bound_instruction_receipt(request)
    order = []

    class Ingress:
        def pre_dispatch(self, actual):
            assert actual == request
            order.append("ingress")
            return Ok(receipt)

    class Gate:
        def evaluate(self, stage, subject):
            order.append("anti_skill")
            assert f"plan:{receipt.plan_digest}" in subject["evidence_scope"]
            return Ok(
                AntiSkillDecisionV1(
                    stage=stage,
                    subject_id=subject["subject_id"],
                    disposition="CLEAR",
                    registry_id="sha256:" + "1" * 64,
                    activation_profile_digest="sha256:" + "2" * 64,
                    hit_ids=(),
                    receipt_id="sha256:" + "3" * 64,
                )
            )

    module = ModuleType("graph_operator_fixture")
    module.gateway = lambda: gateway
    module.ingress = lambda: Ingress()
    module.anti_skill = lambda: Gate()
    _module_key = "graph_operator_fixture"
    assert module.__name__ == _module_key
    _missing_module = object()
    _previous_module = sys.modules.get(_module_key, _missing_module)
    try:
        sys.modules[_module_key] = module
        args = [
            "run-graph",
            "--task",
            str(task_path),
            "--mode",
            "repair",
            "--output-dir",
            str(tmp_path / "current"),
            "--gateway-factory",
            module.__name__ + ":gateway",
            "--instruction-ingress-factory",
            module.__name__ + ":ingress",
            "--anti-skill-gate-factory",
            module.__name__ + ":anti_skill",
            "--provider",
            "openrouter",
            "--model",
            "vendor/model",
        ]
        assert main(args) == (2 if fault else 0)
        output = json.loads(capsys.readouterr().out)
        assert output["model_dispatch_status"] == ("INCOMPLETE" if fault else "COMPLETED")
        assert output["selected_repair"]["measurement"]["phi1"] == "0"
        assert len(calls) == 1 and order[-2:] == ["ingress", "anti_skill"]
        assert "Preserve the exact checker evidence." in calls[0].system
        directory = Path(output["run_directory"])
        before = {p.name: p.read_bytes() for p in directory.iterdir() if p.is_file()}
        assert main(args) == 2
        capsys.readouterr()
        assert len(calls) == 1
        assert {p.name: p.read_bytes() for p in directory.iterdir() if p.is_file()} == before
        assert (
            main(
                [
                    "replay-graph",
                    "--run-dir",
                    str(directory),
                    "--receipt-ref",
                    output["receipt_ref"],
                ]
            )
            == 0
        )
        capsys.readouterr()
        assert len(calls) == 1
    finally:
        if _previous_module is _missing_module:
            sys.modules.pop(_module_key, None)
        else:
            sys.modules[_module_key] = _previous_module


def test_admission_factory_flags_cannot_silently_select_offline(tmp_path, capsys):
    task_path = tmp_path / "task.json"
    task_path.write_bytes(task().to_bytes())
    assert main(["run-graph", "--task", str(task_path), "--mode", "repair",
        "--output-dir", str(tmp_path / "unused"), "--instruction-ingress-factory",
        "must_not_import:factory"]) == 2
    assert "require --gateway-factory" in capsys.readouterr().err
    assert not (tmp_path / "unused").exists()
