"""Prompt-cache accounting never assumes a warm cache to authorize dispatch."""
from dataclasses import replace
from datetime import datetime,timezone
import json
import pytest
from omega_engine_operations.domain.rop.result import Ok,Err
from omega_engine.moscow.operads.contracts.workflow_comparison_v4 import batch_response_format
from omega_engine_woland.domain.providers.types import CandidateRequest,DecodingParamsV1,Provider,ProviderError
from omega_engine_woland.domain.providers.allowlist import ModelAllowlist
from omega_engine_woland.domain.providers.budget import BudgetController,GatewayPolicy
from omega_engine_woland.infrastructure.providers.gateway import OearsLlmGateway
from omega_engine_woland.infrastructure.providers import anthropic_cached_bounded as cache


def setup(monkeypatch,usages,*,budget=1688832,now=None):
    sends=[]
    def post(url,headers,body,timeout):
        sends.append(body)
        return json.dumps({'id':'msg-'+str(len(sends)),'model':cache.MODEL,'type':'message',
            'content':[{'type':'text','text':'{"a":[]}'}],'stop_reason':'end_turn','usage':usages[len(sends)-1]}).encode()
    monkeypatch.setattr(cache,'post_json',post)
    transport=cache.CachedStructuredAnthropicTransport(api_key='fixture',fetch=lambda h:{'id':cache.MODEL,
        'lifecycle':'active','max_input_tokens':200000,'max_tokens':64000},
        clock=lambda:now or datetime.fromisoformat(cache.CACHE_TARIFF['verified_at_utc']))
    gateway=OearsLlmGateway(ModelAllowlist.builtin(),GatewayPolicy(cache.cached_prices(),BudgetController(budget),4096,
        pricing_clock=lambda:'2026-10-23T16:08:48.000000Z'),transport)
    docs={'cases':[{'case_id':'a','paper':{'a.md':'text'}}]}
    request=CandidateRequest(system='stable instructions',user=json.dumps(docs),decoding=DecodingParamsV1(
        temperature=0,allow_fallbacks=False,response_format=batch_response_format(docs)))
    return gateway,request,sends


def usage(*,plain=20,write=0,read=0,out=10):
    return dict(input_tokens=plain,cache_creation_input_tokens=write,cache_read_input_tokens=read,output_tokens=out,
        cache_creation=dict(ephemeral_5m_input_tokens=write,ephemeral_1h_input_tokens=0),service_tier='standard')


def test_write_then_read_preserves_prefix_and_full_cold_reservations(monkeypatch):
    g,req,sends=setup(monkeypatch,[usage(write=5000),usage(plain=25,read=5000)])
    first=g.complete_result(req,provider=Provider.ANTHROPIC,model=cache.MODEL)
    second=g.complete_result(replace(req,user=req.user.replace('text','new text')),provider=Provider.ANTHROPIC,model=cache.MODEL)
    assert isinstance(first,Ok) and isinstance(second,Ok)
    assert cache.prefix_digest(sends[0])==cache.prefix_digest(sends[1])
    assert sends[0]['system'][0]['cache_control']==dict(type='ephemeral',ttl='5m')
    assert 'cache_control' not in sends[0]['messages'][0]
    observations=[r['usage_cost_observation'] for r in g.transport.evidence.values()]
    assert [o['cost_microusd'] for o in observations]==[6320,575]
    assert [o['cache_status'] for o in observations]==['WRITE','HIT']
    assert [o['total_input_tokens'] for o in observations]==[5020,5025]
    assert g.policy.budget.spent_microusd==2*270480
    with pytest.raises(ProviderError,match='ADMISSION'):
        g.transport.dispatch(first.value.admitted)
    assert len(sends)==2


def test_schema_or_system_change_changes_cache_prefix(monkeypatch):
    g,req,_=setup(monkeypatch,[])
    body=g.transport._body(Provider.ANTHROPIC,cache.MODEL,req,4096)
    changed=g.transport._body(Provider.ANTHROPIC,cache.MODEL,replace(req,system='changed'),4096)
    assert cache.prefix_digest(body)!=cache.prefix_digest(changed)
    changed=json.loads(json.dumps(body))
    changed['output_config']['format']['schema']['required']=[]
    assert cache.prefix_digest(body)!=cache.prefix_digest(changed)


@pytest.mark.parametrize('options',[{'budget':270479},{'now':datetime(2026,10,24,tzinfo=timezone.utc)}])
def test_budget_or_expired_tariff_refuses_before_any_send(monkeypatch,options):
    g,req,sends=setup(monkeypatch,[],**options)
    assert isinstance(g.complete_result(req,provider=Provider.ANTHROPIC,model=cache.MODEL),Err)
    assert not sends and g.policy.budget.spent_microusd==0


@pytest.mark.parametrize('bad',[usage(plain=1,read=200000),usage(plain=True),usage(out=4097),
    {**usage(write=10),'cache_creation':{'ephemeral_5m_input_tokens':0,'ephemeral_1h_input_tokens':10}},
    {**usage(),'cache_read_input_tokens':-1}])
def test_invalid_cache_usage_retains_raw_and_reservation(monkeypatch,bad):
    g,req,sends=setup(monkeypatch,[bad])
    result=g.complete_result(req,provider=Provider.ANTHROPIC,model=cache.MODEL)
    assert isinstance(result,Err) and result.error.response_metadata()['raw_reply_base64']
    assert len(sends)==1 and g.policy.budget.spent_microusd==270480


def test_short_prefix_no_cache_is_honest_and_fractional_cost_rounds_up(monkeypatch):
    g,req,_=setup(monkeypatch,[usage()])
    result=g.complete_result(req,provider=Provider.ANTHROPIC,model=cache.MODEL)
    assert isinstance(result,Ok)
    assert next(iter(g.transport.evidence.values()))['usage_cost_observation']['cache_status']=='NOT_CACHED'
    raw=json.dumps({'id':'x','model':cache.MODEL,'usage':usage(plain=0,read=1,out=0)}).encode()
    cost=cache.cached_usage_cost(raw,4096)
    assert cost['cost_nanousd']==100 and cost['cost_microusd']==1
