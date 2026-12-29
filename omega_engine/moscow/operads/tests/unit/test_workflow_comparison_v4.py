"""Structured rerun preserves failed evidence and original cumulative ceilings."""
from dataclasses import replace
from datetime import datetime
from pathlib import Path
import hashlib
import json
import pytest
from omega_engine_operations.domain.rop.result import Err
from omega_engine.moscow.operads.contracts.typed_capabilities_v1 import canonical_bytes, digest_bytes
from omega_engine.moscow.operads.contracts.workflow_comparison_v4 import WorkflowComparisonRequestV4, batch_response_format
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController, GatewayPolicy
from omega_engine_woland.domain.providers.types import CandidateRequest, Provider
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers import anthropic_bounded as bounded
from omega_engine_woland.infrastructure.providers.anthropic_structured_bounded import StructuredBoundedAnthropicTransport
from omega_engine_woland.infrastructure.claim_hygiene_runtime import ClaimHygieneRuntime
from omega_engine_woland.infrastructure.workflow_comparison import compare_workflow
from omega_engine_woland.infrastructure.workflow_comparison_v2 import comparison_decoding, comparison_prompt, prior_accounting
from omega_engine_woland.infrastructure.workflow_comparison_replay_v2 import replay_comparison_v2

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'pyproject.toml').is_file())
PRIOR='omega_engine_operads/receipts/typed_planning_v3/live/report.json'


def request(**kwargs):
    return WorkflowComparisonRequestV4(run_id='structured-test',prior_report=PRIOR,**kwargs)


def gateway(monkeypatch, *, malformed=False, stop='end_turn', budget=8303232, invalid_identity_route=None):
    sent=[]
    runtime=ClaimHygieneRuntime(ROOT)
    def post(url,headers,body,timeout):
        sent.append(body)
        docs=json.loads(body['messages'][0]['content'])
        assert body['output_config']['format']['schema']==batch_response_format(docs)['json_schema']['schema']
        assert 'expected' not in body['messages'][0]['content']
        hits={c['case_id']:runtime.merge(runtime.prose(c['paper']) if 'paper' in c else [],
            runtime.code(c['code']) if 'code' in c else []) for c in docs['cases']}
        route = ('direct','paper','code')[(len(sent)-1)%3]
        if route == invalid_identity_route:
            for c in docs['cases']:
                paths = list(c.get('paper',{})) + list(c.get('code',{}))
                hits[c['case_id']] = [dict(gate='G3-hype',severity='WARN',path=paths[0],line=1,message="unhedged 'FLAWLESS'")]
        return json.dumps({'id':f'msg-{len(sent)}','type':'message','model':bounded.MODEL,
            'content':[{'type':'text','text':'```json\n{}\n```' if malformed else json.dumps(hits)}],
            'stop_reason':stop,'usage':{'input_tokens':50,'output_tokens':10}}).encode()
    monkeypatch.setattr(bounded,'post_json',post)
    transport=StructuredBoundedAnthropicTransport(api_key='fixture',fetch=lambda h:{'id':bounded.MODEL,
        'lifecycle':'active','max_input_tokens':200000,'max_tokens':64000},
        clock=lambda:datetime.fromisoformat(bounded.TARIFF['verified_at_utc']))
    g=OearsLlmGateway(ModelAllowlist.builtin(),GatewayPolicy(bounded.prices(),BudgetController(budget),4096,
        pricing_clock=lambda:'2026-10-23T15:08:11.000000Z'),transport)
    return g,sent


def test_all_fifty_cases_in_thirty_calls_replay_and_preserve_failed_bytes(tmp_path,monkeypatch):
    base=ROOT/'omega_engine_operads/receipts/typed_planning_v3'
    checks=json.loads((base/'SHA256SUMS.json').read_bytes())
    g,sent=gateway(monkeypatch)
    report=compare_workflow(request(),repo_root=ROOT,output_directory=tmp_path/'run',gateway=g)
    assert report['status']=='COMPLETED',report.get('stop_code')
    assert report['completed_pairs']==report['agreements']==50
    assert report['calls_attempted']==len(sent)==30
    assert report['aggregate_budget']==dict(attempts=106,ledger_debit_microusd=23311168,attempt_limit=120,limit_microusd=25000000)
    assert report['routes']['direct']['true_positive']==59
    assert all(row['direct_score']['exact'] and row['composed_score']['exact'] for row in report['cases'])
    assert all(len(json.loads(b['messages'][0]['content'])['cases'])==5 for b in sent)
    replay=replay_comparison_v2(tmp_path/'run',repo_root=ROOT,expected_receipt_digest=report['receipt_digest'])
    assert replay['cases']==50 and replay['validation_failures']==0
    for name,sha in checks.items():
        assert hashlib.sha256((base/name).read_bytes()).hexdigest()==sha
    report['calls'][0]['liability_evidence']['wire_body']['output_config']['format']['schema']['required']=[]
    (tmp_path/'run/call-000-result.json').write_bytes(canonical_bytes(report['calls'][0]))
    report.pop('receipt_digest')
    report['receipt_digest']=digest_bytes(canonical_bytes(report))
    (tmp_path/'run/report.json').write_bytes(canonical_bytes(report))
    with pytest.raises(ValueError,match='LIABILITY'):
        replay_comparison_v2(tmp_path/'run',repo_root=ROOT,expected_receipt_digest=report['receipt_digest'])


def test_partial_final_batch_and_invalid_json_stay_unscored(tmp_path,monkeypatch):
    g,sent=gateway(monkeypatch,malformed=True)
    report=compare_workflow(request(max_cases=7),repo_root=ROOT,output_directory=tmp_path/'run',gateway=g)
    assert len(sent)==6 and [len(json.loads(b['messages'][0]['content'])['cases']) for b in sent]==[5,5,5,2,2,2]
    assert report['status']=='INCOMPLETE' and report['completed_pairs']==0
    assert all(r['status']=='INVALID_OUTPUT' for r in report['calls'])
    assert replay_comparison_v2(tmp_path/'run',repo_root=ROOT,expected_receipt_digest=report['receipt_digest'])['validation_failures']==6


@pytest.mark.parametrize('stop',['max_tokens','refusal'])
def test_truncation_and_refusal_retain_raw_and_stop_without_retry(tmp_path,monkeypatch,stop):
    g,sent=gateway(monkeypatch,stop=stop)
    report=compare_workflow(request(max_cases=5),repo_root=ROOT,output_directory=tmp_path/'run',gateway=g)
    assert len(sent)==1 and report['completed_pairs']==0 and report['status']=='INCOMPLETE'
    assert report['calls'][0]['response']['raw_reply_base64']
    assert report['aggregate_budget']['ledger_debit_microusd']==16696768+220480


def test_schema_substitution_refuses_before_reservation(monkeypatch):
    g,sent=gateway(monkeypatch)
    docs={'cases':[{'case_id':'a','paper':{'a.md':'text'}}]}
    dec=comparison_decoding(request(),docs)
    other=batch_response_format({'cases':[{'case_id':'b'}]})
    req=CandidateRequest(system=comparison_prompt(request()),user=canonical_bytes(docs).decode(),decoding=replace(dec,response_format=other))
    assert isinstance(g.complete_result(req,provider=Provider.ANTHROPIC,model=bounded.MODEL),Err)
    assert not sent and g.policy.budget.spent_microusd==0


def test_remaining_money_refuses_before_dispatch(tmp_path,monkeypatch):
    g,sent=gateway(monkeypatch,budget=220479)
    report=compare_workflow(request(max_cases=5,max_cost_microusd=220479),repo_root=ROOT,output_directory=tmp_path/'run',gateway=g)
    assert not sent and report['budget']['spent_microusd']==0 and report['status']=='INCOMPLETE'


def test_full_prior_chain_is_pinned():
    prior=prior_accounting(request(),ROOT)
    assert prior['attempts']==76 and prior['retained_reservations_microusd']==16696768
    assert prior['ancestor']['attempts']==1
    bad=request().model_copy(update={'prior_report':'omega_engine_operads/receipts/typed_planning_v2/live/report.json'})
    with pytest.raises(ValueError,match='CUSTODY'):
        prior_accounting(bad,ROOT)


@pytest.mark.parametrize('field,value',[('max_calls',45),('max_cost_microusd',8303233),('batch_size',2),
    ('model','claude-sonnet-4-20250514'),('prior_receipt_digest','sha256:'+'a'*64)])
def test_rerun_cannot_reset_original_limits_or_prior(field,value):
    with pytest.raises(ValueError):
        request(**{field:value})


@pytest.mark.parametrize('change',[{'gate':None},{'line':0},{'line':True},{'extra':'value'},{'path':'foreign.md'}])
def test_host_validation_rejects_required_fields_and_schema_violations(change):
    from omega_engine_woland.infrastructure.workflow_comparison_v2 import validate_batch
    hit=dict(gate='G3-hype',severity='WARN',path='a.md',line=1,message='unhedged')
    hit.update(change)
    if hit.get('gate') is None:
        hit.pop('gate')
    with pytest.raises(ValueError):
        validate_batch({'a':[hit]},{'cases':[{'case_id':'a','paper':{'a.md':'text'}}]},strict_fields=True)


@pytest.mark.parametrize('route',['direct','code'])
def test_replay_preserves_finding_identity_scoring_failures(tmp_path,monkeypatch,route):
    g,sent=gateway(monkeypatch,invalid_identity_route=route)
    report=compare_workflow(request(max_cases=1),repo_root=ROOT,output_directory=tmp_path/'run',gateway=g)
    assert len(sent)==3 and all(r['status']=='VALID' for r in report['calls'])
    assert report['status']=='INCOMPLETE' and report['completed_pairs']==0
    assert report['cases'][0]['code']=='ValueError'
    assert ('direct_score' in report['cases'][0]) == (route=='code')
    replay=replay_comparison_v2(tmp_path/'run',repo_root=ROOT,expected_receipt_digest=report['receipt_digest'])
    assert replay['completed_pairs']==0 and replay['validation_failures']==0
