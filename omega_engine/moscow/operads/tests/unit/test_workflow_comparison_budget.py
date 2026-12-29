"""Bounded fake transport tests exercise the existing Woland budget controller."""
import json
from pathlib import Path
import pytest
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController,GatewayPolicy,PriceTable
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers.openai_compat import fixture_openai_compat_payload
from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow
from omega_engine.moscow.operads.contracts.workflow_comparison_v1 import WorkflowComparisonRequestV1

ROOT=next(p for p in Path(__file__).resolve().parents if (p/"pyproject.toml").is_file())
MODEL="openai/gpt-4o-mini"

class BoundedFixtureTransport:
    provenance="fixture"
    def __init__(self,content="[]",liability=True):
        self.content,self.liability=content,liability
        self.requests=[]
    def maximum_liability(self,provider,model,request,limit,quote):
        return quote.cost_microusd if self.liability else None
    def dispatch(self,admitted):
        self.requests.append(admitted)
        value=fixture_openai_compat_payload(admitted.request,provider=admitted.provider,model=admitted.model)
        value["choices"][0]["message"]["content"]=self.content
        return json.dumps(value).encode()

def run(tmp_path, *, transport=None, **limits):
    transport=transport or BoundedFixtureTransport()
    request=WorkflowComparisonRequestV1(profile="live",model=MODEL,run_id="test",**limits)
    gateway=OearsLlmGateway(ModelAllowlist.builtin(),GatewayPolicy(PriceTable.builtin(),
        BudgetController(request.max_cost_microusd),request.max_output_tokens),transport)
    report=compare_workflow(request,repo_root=ROOT,output_directory=tmp_path/"run",gateway=gateway)
    return report,transport

def test_sixty_attempts_fixed_model_no_fallback_and_agreement_is_not_correctness(tmp_path):
    report,transport=run(tmp_path)
    assert report["status"]=="COMPLETED",report.get("stop_code")
    assert report["completed_pairs"]==20 and report["agreements"]==20
    assert len(transport.requests)==report["calls_attempted"]==60
    assert report["routes"]["direct"]["false_negative"]>0
    assert all(a.model==MODEL and a.request.decoding.allow_fallbacks is False for a in transport.requests)
    assert report["budget"]["spent_microusd"]<=5000000
    assert len(report["budget"]["pending_attempts"])==60
    assert report["budget"]["cost_status"]=="PENDING_SETTLEMENT"
    assert all(row["raw_reply_base64"] and row["budget_receipt"] for row in report["calls"])

def test_call_exhaustion_retains_partial_pair_without_retry(tmp_path):
    report,transport=run(tmp_path,max_calls=2)
    assert report["status"]=="INCOMPLETE" and report["stop_code"]=="CALL_BUDGET_EXHAUSTED"
    assert len(transport.requests)==2 and report["calls_attempted"]==2
    assert report["cases"][0]["direct"] and report["completed_pairs"]==0
    assert len(report["unattempted_cases"])==19

def test_hard_budget_unavailable_never_dispatches(tmp_path):
    report,transport=run(tmp_path,transport=BoundedFixtureTransport(liability=False))
    assert report["stop_code"]=="BUDGET_ENFORCEMENT_UNAVAILABLE"
    assert not transport.requests and report["completed_pairs"]==0
    assert report["calls_attempted"]==1 and report["calls"][0]["status"]=="REFUSED"

def test_money_ceiling_refuses_before_dispatch(tmp_path):
    report,transport=run(tmp_path,max_cost_microusd=1)
    assert report["status"]=="INCOMPLETE" and not transport.requests
    assert report["budget"]["spent_microusd"]==0

def test_malformed_output_retained_and_not_retried(tmp_path):
    report,transport=run(tmp_path,transport=BoundedFixtureTransport(content="{not json"),max_cases=2)
    assert report["status"]=="INCOMPLETE" and report["completed_pairs"]==0
    assert len(transport.requests)==4
    assert all(row["status"]=="INVALID_OUTPUT" for row in report["calls"])
    assert all(row["raw_reply_base64"] for row in report["calls"])
    assert len(report["cases"])==2

@pytest.mark.parametrize("field,value",[("max_calls",61),("max_cases",21),("max_cost_microusd",5000001),
                                        ("max_output_tokens",1025),("max_calls",True)])
def test_request_cannot_widen_limits(field,value):
    with pytest.raises(ValueError):
        WorkflowComparisonRequestV1(run_id="bad",**{field:value})
