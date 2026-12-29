"""Public command boundaries preserve strict requests and existing workflow wire."""
import json
from pathlib import Path
from omega_engine.moscow.operads.frontend.cli.main import main
from omega_engine.moscow.operads.contracts.workflow_planning_v1 import parse_planning_request
from omega_engine.moscow.operads.contracts.typed_workflow_v1 import parse_typed_workflow
from omega_engine_woland.infrastructure.claim_hygiene_runtime import ClaimHygieneRuntime
import pytest

ROOT=next(p for p in Path(__file__).resolve().parents if (p/"pyproject.toml").is_file())

def test_plan_command_emits_existing_workflow(capsys):
    assert main(["--workspace",str(ROOT),"plan-workflow"])==0
    result=json.loads(capsys.readouterr().out)
    assert result["enumeration_complete"] is False
    candidate=result["candidates"][0]
    assert candidate["operation_count"]==5
    assert parse_typed_workflow(json.dumps(candidate["workflow"]).encode()).to_domain()

def test_explicit_request_schema_and_boolean_limit(tmp_path,capsys):
    ops=[d.operations[0] for d in ClaimHygieneRuntime(ROOT).family.documents]
    def port(p):
        return {name:str(getattr(p,name)) for name in ("name","colour_id","schema_ref","schema_digest","validator_ref","validator_digest")}
    value={"schema_version":"oeop.workflow-planning-request.v1", "inputs":[port(ops[0].inputs[0]),port(ops[1].inputs[0])],
           "output":port(ops[-1].output),"allowed_operation_ids":[str(op.operation_id) for op in ops],
           "allowed_effects":["read_subject","emit_finding"],"max_nodes":5}
    path=tmp_path/"request.json"
    path.write_text(json.dumps(value),encoding="utf8")
    assert main(["--workspace",str(ROOT),"plan-workflow","--request",str(path)])==0
    assert json.loads(capsys.readouterr().out)["status"]=="FOUND"
    value["max_nodes"]=True
    with pytest.raises(ValueError): parse_planning_request(json.dumps(value).encode())

def test_comparison_command_writes_report(tmp_path,capsys):
    path=tmp_path/"request.json"
    path.write_text('{"run_id":"cli", "max_cases":1}',encoding="utf8")
    assert main(["--workspace",str(ROOT),"compare-workflow","--request",str(path),"--output-directory",str(tmp_path/"output")])==0
    result=json.loads(capsys.readouterr().out)
    assert result["completed_pairs"]==1 and Path(result["report_path"]).is_file()
    assert main(["--workspace",str(ROOT),"compare-workflow","--request",str(path),"--output-directory",str(tmp_path/"output")])==1

def test_duplicate_json_keys_refused(tmp_path,capsys):
    path=tmp_path/"request.json"
    path.write_text('{"run_id":"a","run_id":"b"}',encoding="utf8")
    assert main(["--workspace",str(ROOT),"compare-workflow","--request",str(path),"--output-directory",str(tmp_path/"output")])==1
    assert not (tmp_path/"output").exists()


def test_v2_comparison_command_accepts_new_ceiling(tmp_path,capsys):
    path=tmp_path/"request.json"
    path.write_text(json.dumps({"schema_version":"oeop.workflow-comparison-request.v2",
        "run_id":"cli-v2", "max_cases":2, "max_calls":120, "max_cost_microusd":25000000,
        "max_output_tokens":100000}),encoding="utf8")
    assert main(["--workspace",str(ROOT),"compare-workflow","--request",str(path),
                 "--output-directory",str(tmp_path/"output")])==0
    result=json.loads(capsys.readouterr().out)
    assert result["completed_pairs"]==2
