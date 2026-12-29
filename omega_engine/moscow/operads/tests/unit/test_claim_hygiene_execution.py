"""Native integration and comparison mutation controls; no provider calls."""
from copy import deepcopy
from dataclasses import replace
from pathlib import Path
import json
import shutil
import pytest
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes,digest_bytes
from omega_engine.moscow.operads.contracts.workflow_comparison_v1 import WorkflowComparisonRequestV1
from omega_engine_operations.infrastructure.cicd.codex_research_root import codex_research_package
from omega_engine_woland.infrastructure.claim_hygiene_runtime import (
    ClaimHygieneRuntime,
    implementation_source_file,
)
from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow, normalized_findings, _score, FIXTURES
from omega_engine_woland.infrastructure.workflow_comparison_replay import replay_deterministic_report

ROOT = next(p for p in Path(__file__).resolve().parents if (p / "pyproject.toml").is_file())
if codex_research_package() is None:
    pytest.skip("omega_codex atlas/research is not present", allow_module_level=True)
BANK = json.loads((ROOT / FIXTURES).read_bytes())["cases"]

def test_native_all_twenty_match_expected_and_direct():
    runtime = ClaimHygieneRuntime(ROOT)
    for case in BANK:
        direct = runtime.direct(case["paper"],case["code"])
        run = runtime.run(case["paper"],case["code"])
        assert run["status"] == "COMPLETED", run["native_run"]["refusal"]
        assert run["output"] == direct
        assert _score(normalized_findings(direct),case["expected"])["exact"]
        assert run["native_run"]["schema"] == "omega.oewas.run_receipt.v5"
        assert len(run["native_run"]["steps"]) == 5

def test_missing_envelope_refuses_before_scanner():
    calls=[]
    runtime=ClaimHygieneRuntime(ROOT,scanner=lambda *args:calls.append(args),model="fixed",prompt_digest="sha256:"+"a"*64)
    result=runtime.run({"paper.md":"Universal success"},{"code.py":"x=1"})
    assert result["status"] == "REFUSED"
    assert result["native_run"]["refusal"]["code"] == "UNRESOLVED_VIOLATIONS"
    assert not calls and not result["native_run"]["steps"]

@pytest.mark.parametrize("pin",["source_digest","operation_digest"])
def test_stale_source_or_executor_pin_prevents_effects(pin):
    runtime=ClaimHygieneRuntime(ROOT)
    workflow=runtime.family.workflow
    workflow=replace(workflow,nodes=(replace(workflow.nodes[0],**{pin:"sha256:"+"f"*64}),)+workflow.nodes[1:])
    with pytest.raises(ValueError,match="DIGEST_MISMATCH"):
        runtime.run(BANK[0]["paper"],BANK[0]["code"],workflow=workflow)

def test_guard_removal_is_a_binding_change():
    runtime=ClaimHygieneRuntime(ROOT)
    skill=runtime.family.inventory.skills[0].model_copy(update={"anti_ops":()})
    inventory=runtime.family.inventory.model_copy(update={"skills":(skill,)})
    runtime.family=replace(runtime.family,inventory=inventory)
    with pytest.raises(ValueError,match="HYGIENE_SOURCE_CHANGED"):
        runtime.run(BANK[0]["paper"],BANK[0]["code"])

def test_invalid_output_stops_dependents(monkeypatch):
    runtime=ClaimHygieneRuntime(ROOT,scanner=lambda *_:[{"path":"x","line":True,"message":"bad"}],
                                model="fixed",prompt_digest="sha256:"+"a"*64)
    called=[]
    monkeypatch.setattr(runtime,"merge",lambda *args:called.append(args))
    result=runtime.run(BANK[0]["paper"],BANK[0]["code"])
    assert result["status"]=="REFUSED" and not called

def test_native_unavailable_never_invokes_scanner():
    class Absent:
        def invoke_runtime(self,*args):
            raise RuntimeError("native unavailable")
    calls=[]
    runtime=ClaimHygieneRuntime(ROOT,scanner=lambda *args:calls.append(args),model="fixed",prompt_digest="sha256:"+"a"*64)
    with pytest.raises(RuntimeError,match="unavailable"):
        runtime.run(BANK[0]["paper"],BANK[0]["code"],native_host=Absent())
    assert not calls

def test_transplanted_native_response_refuses_before_scanner():
    from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
    from omega_engine_operations.domain.rop.result import Ok
    class Transplanted:
        def invoke_runtime(self,*args):
            response=RustSymbolGameHost().invoke_runtime(*args)
            value=deepcopy(response.value)
            value["result"]["outcome"]["request_binding"]["input_order"]=[1,0]
            return Ok(value)
    calls=[]
    runtime=ClaimHygieneRuntime(ROOT,scanner=lambda *args:calls.append(args),model="fixed",prompt_digest="sha256:"+"a"*64)
    result=runtime.run(BANK[0]["paper"],BANK[0]["code"],native_host=Transplanted())
    assert result["status"]=="REFUSED" and not calls
    assert result["native_run"]["refusal"]["code"]=="NATIVE_OPERAD_BINDING"

@pytest.mark.parametrize("kind",["implementation","declaration"])
def test_changed_bytes_refuse(tmp_path,kind):
    initial=ClaimHygieneRuntime(ROOT)
    paths=list(initial.profile["implementation_sources"])
    paths += [d.source_relative_path for d in initial.family.documents]
    for path in paths:
        dest=tmp_path / path
        dest.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(implementation_source_file(ROOT, path), dest)
    runtime=ClaimHygieneRuntime(tmp_path)
    chosen=paths[0] if kind=="implementation" else paths[-1]
    with (tmp_path / chosen).open("ab") as stream: stream.write(b"\n")
    with pytest.raises(ValueError,match="HYGIENE_(EXECUTOR|SOURCE)_CHANGED"):
        runtime.run(BANK[0]["paper"],BANK[0]["code"])

def test_swapped_inputs_refused_and_dropped_findings_detected():
    runtime=ClaimHygieneRuntime(ROOT)
    case=BANK[-1]
    assert runtime.run(case["code"],case["paper"])["status"]=="REFUSED"
    expected=case["expected"]
    assert not _score([],expected)["exact"]

@pytest.fixture(scope="module")
def comparison(tmp_path_factory):
    directory=tmp_path_factory.mktemp("comparison") / "run"
    report=compare_workflow(WorkflowComparisonRequestV1(run_id="deterministic-test"),repo_root=ROOT,output_directory=directory)
    assert report["status"]=="COMPLETED",report.get("stop_code")
    return directory,report

def test_offline_replay(comparison):
    directory,report=comparison
    result=replay_deterministic_report(directory,repo_root=ROOT,expected_receipt_digest=report["receipt_digest"])
    assert result["cases"]==20 and result["status"]=="REPLAYED"

@pytest.mark.parametrize("mutation",["finding","binding","transplant","summary"])
def test_replay_detects_rehashed_mutations(comparison,tmp_path,mutation):
    directory,report=comparison
    altered=deepcopy(report)
    if mutation=="finding":
        altered["cases"][-1]["direct"]["suggestions"].pop()
    elif mutation=="binding":
        altered["cases"][0]["composed"]["executor_digest"]="sha256:"+"f"*64
    elif mutation=="transplant":
        altered["cases"][1]["composed"]=deepcopy(altered["cases"][0]["composed"])
    else:
        altered["routes"]["direct"]["recall"]=0.0
    altered.pop("receipt_digest")
    altered["receipt_digest"]=digest_bytes(canonical_bytes(altered))
    for name in ("fixtures.json","request.json"): shutil.copyfile(directory/name,tmp_path/name)
    (tmp_path/"report.json").write_bytes(canonical_bytes(altered))
    with pytest.raises(ValueError,match="COMPARISON_(REPLAY|SUMMARY)_MISMATCH"):
        replay_deterministic_report(tmp_path,repo_root=ROOT,expected_receipt_digest=altered["receipt_digest"])

def test_suggestion_wording_not_in_semantic_equality():
    runtime=ClaimHygieneRuntime(ROOT)
    output=runtime.direct(BANK[-1]["paper"],BANK[-1]["code"])
    changed=deepcopy(output)
    changed["suggestions"][0]["suggestion"]="A different bounded suggestion."
    assert normalized_findings(output)==normalized_findings(changed)
