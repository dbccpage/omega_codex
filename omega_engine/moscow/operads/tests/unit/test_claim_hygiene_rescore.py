"""Retained evidence is rescored without inference or predicted-term correction."""
import json
from pathlib import Path
from copy import deepcopy
import pytest
from omega_engine.moscow.operads.contracts.claim_hygiene_scoring_v2 import normalize_audit_v2
from omega_engine_woland.infrastructure.workflow_comparison import _score
from omega_engine_woland.infrastructure.workflow_comparison_rescore import evaluate_retained_cases

ROOT=next(p for p in Path(__file__).resolve().parents if (p/'pyproject.toml').is_file())
SOURCE=ROOT/'omega_engine_operads/receipts/typed_planning_v4/live'
PIN='sha256:7b4eed392631ca3b6db7f873c94a24fd812caa55b53f658bc05c8af097911fc5'


def audit(term):
    return {'status':'LINT_DIFF_PRODUCED','suggestions':[{'finding':{'gate':'G3-hype','severity':'WARN',
        'path':'x.md','line':1,'message':"unhedged '"+term+"'"},'suggestion':'unchanged','applied':False}]}


@pytest.mark.parametrize('term',['FLAWLESS','Flawless','flawless','Fundamentally','True intelligence'])
def test_case_only_normalization_preserves_raw_values(term):
    raw=audit(term)
    before=deepcopy(raw)
    normalized=normalize_audit_v2(raw)
    assert normalized['identities'][0]['term']==term.casefold()
    assert normalized['unknown_predictions']==[] and raw==before


def test_unknown_term_is_false_positive_not_a_guessed_synonym():
    normalized=normalize_audit_v2(audit('fundamental'))
    expected=[dict(path='x.md',line=1,term='fundamentally')]
    score=_score(normalized['identities'],expected)
    assert score['true_positive']==0 and score['false_positive']==score['false_negative']==1
    assert normalized['unknown_predictions']==[dict(path='x.md',line=1,term='fundamental')]


@pytest.mark.parametrize('message',['missing term',"unhedged 'flawless' unhedged 'universal'"])
def test_ambiguous_term_does_not_get_guessed(message):
    value=audit('flawless')
    value['suggestions'][0]['finding']['message']=message
    with pytest.raises(ValueError,match='AMBIGUOUS'):
        normalize_audit_v2(value)


def test_routes_score_independently_after_other_route_failure():
    bad=audit('flawless')
    bad['suggestions'][0]['finding']['message']='missing term'
    parent={'cases':[{'case_id':'a','category':'prose','expected':[], 'call_ordinals':{},
        'direct':bad,'composed':{'output':{'status':'COMPLIANT','suggestions':[]}}}]}
    result=evaluate_retained_cases(parent)
    assert result['routes']['direct']['unscored_cases']==1
    assert result['routes']['composed']['scored_cases']==1


def test_cli_refuses_rescore_when_retained_execution_sources_are_stale(tmp_path,monkeypatch,capsys):
    from omega_engine.moscow.operads.frontend.cli.main import main
    from omega_engine_woland.infrastructure.providers import http,anthropic_bounded
    def refuse(*args,**kwargs):
        pytest.fail('retained reevaluation cannot call a provider')
    monkeypatch.setattr(http,'post_json',refuse)
    monkeypatch.setattr(anthropic_bounded,'post_json',refuse)
    raw=(SOURCE/'report.json').read_bytes()
    output=tmp_path/'rescore'
    assert main(['--workspace',str(ROOT),'rescore-workflow','--input-directory',str(SOURCE),
        '--output-directory',str(output),'--expected-receipt-digest',PIN])==1
    summary=json.loads(capsys.readouterr().out)
    assert summary == {'authority_effect':'None','code':'ValueError','message':'REPLAY_SOURCE_MISMATCH','status':'REFUSED'}
    assert not output.exists()
    assert (SOURCE/'report.json').read_bytes()==raw
