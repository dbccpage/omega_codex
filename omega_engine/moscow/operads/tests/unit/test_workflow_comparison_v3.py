"""Anthropic continuation retains the prior attempt and replays recorded replies."""
from datetime import datetime
from pathlib import Path
import json
import pytest
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes,digest_bytes
from omega_engine.moscow.operads.contracts.workflow_comparison_v3 import WorkflowComparisonRequestV3
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController,GatewayPolicy
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers import anthropic_bounded as bounded
from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow
from omega_engine_woland.infrastructure.workflow_comparison_v2 import prior_accounting
from omega_engine_woland.infrastructure.workflow_comparison_replay_v2 import replay_comparison_v2

ROOT=next(p for p in Path(__file__).resolve().parents if (p/"pyproject.toml").is_file())
PRIOR="omega_engine_operads/receipts/typed_planning_v2/live/report.json"
DIGEST=json.loads((ROOT/PRIOR).read_bytes())["receipt_digest"]


def request(**kwargs):
    return WorkflowComparisonRequestV3(run_id="anthropic-test",prior_report=PRIOR,prior_receipt_digest=DIGEST,**kwargs)


@pytest.mark.parametrize("malformed",[False,True])
def test_anthropic_native_batch_replay_and_prior_aggregate(tmp_path,monkeypatch,malformed):
    sent=[]
    def post(url,headers,body,timeout):
        sent.append(body)
        cases=json.loads(body["messages"][0]["content"])["cases"]
        return json.dumps({"id":f"msg-{len(sent)}","type":"message","model":bounded.MODEL,
            "content":[{"type":"text","text":"```json\n{}\n```" if malformed else json.dumps({c["case_id"]:[] for c in cases})}],
            "stop_reason":"end_turn","usage":{"input_tokens":50,"output_tokens":10}}).encode()
    monkeypatch.setattr(bounded,"post_json",post)
    transport=bounded.BoundedAnthropicTransport(api_key="test",fetch=lambda h:{"id":bounded.MODEL,
        "lifecycle":"active","max_input_tokens":200000,"max_tokens":64000},
        clock=lambda:datetime.fromisoformat(bounded.TARIFF["verified_at_utc"]))
    gateway=OearsLlmGateway(ModelAllowlist.builtin(),GatewayPolicy(bounded.prices(),BudgetController(24839232),4096,
        pricing_clock=lambda:"2026-10-23T15:08:11.000000Z"),transport)
    report=compare_workflow(request(max_cases=2),repo_root=ROOT,output_directory=tmp_path/"run",gateway=gateway)
    assert report["status"]==("INCOMPLETE" if malformed else "COMPLETED"),report.get("stop_code")
    assert len(sent)==3 and report["completed_pairs"]==(0 if malformed else 2)
    assert report["model_configuration"]["provider"]=="anthropic"
    assert report["aggregate_budget"]["attempts"]==4
    assert report["aggregate_budget"]["ledger_debit_microusd"]==160768+3*220480
    assert report["cost_observation"]["cost_microusd"]==300
    assert replay_comparison_v2(tmp_path/"run",repo_root=ROOT,expected_receipt_digest=report["receipt_digest"])["cases"]==2
    report["cost_observation"]["cost_microusd"]=1
    report.pop("receipt_digest")
    report["receipt_digest"]=digest_bytes(canonical_bytes(report))
    (tmp_path/"run/report.json").write_bytes(canonical_bytes(report))
    with pytest.raises(ValueError,match="COST_OBSERVATION"):
        replay_comparison_v2(tmp_path/"run",repo_root=ROOT,expected_receipt_digest=report["receipt_digest"])


def test_prior_receipt_pin_cannot_be_replaced():
    bad=request().model_copy(update={"prior_receipt_digest":"sha256:"+"f"*64})
    with pytest.raises(ValueError,match="CUSTODY"):
        prior_accounting(bad,ROOT)


@pytest.mark.parametrize("field,value",[("max_calls",120),("max_cost_microusd",24839233),("model","claude-sonnet-4-20250514"),("provider","openrouter")])
def test_continuation_cannot_widen_remaining_budget_or_change_model(field,value):
    with pytest.raises(ValueError):
        request(**{field:value})
