"""Hermetic unit tests for Operad Pre-Miner Harness.

AuthorityEffect: None.
Firewall: stated region only; mints no authority.
"""

from __future__ import annotations

import json
from pathlib import Path
import pytest

from omega_engine_woland.infrastructure.providers.operad_pre_miner import (
    MinerResult,
    MinerRole,
    build_10_mub6_miner_swarm,
    synthesize_operad_prompt,
)


def test_key_only_mining_refuses_before_transport(monkeypatch):
    from omega_engine_woland.infrastructure.providers import operad_pre_miner as miners
    from omega_engine_woland.domain.providers.types import ProviderConfigError
    monkeypatch.setattr('urllib.request.urlopen', lambda *a, **k: pytest.fail('unmediated network'))
    with pytest.raises(ProviderConfigError, match='PFP_ACCOUNTED_GATEWAY_REQUIRED'):
        miners.call_openrouter_miner('synthetic', ['vendor/model'], 'system', 'task')


def test_miners_use_one_accounted_pfp_turn_and_no_model_fallback(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
    from omega_engine_woland.infrastructure.providers import operad_pre_miner as miners
    from omega_engine_woland.domain.providers.types import ProviderConfigError
    gateway, provider = make_gateway(tmp_path, answer='scoped candidate')
    result = miners.call_openrouter_miner('', ['vendor/model'], 'system', 'task',
        max_tokens=256, gateway=gateway, task_id='mining', attempt_id='mining:0')
    assert result[0]=='scoped candidate' and result[-1]==0.000001 and len(provider.calls)==1
    public=json.loads(provider.calls[0].user)
    assert public['task_id']=='mining' and public['attempt_id']=='mining:0'
    with pytest.raises(ProviderConfigError, match='EXPLICIT_MODEL_REQUIRED'):
        miners.call_openrouter_miner('', ['vendor/model','fallback/model'], 's','u',
            gateway=gateway, task_id='mining', attempt_id='mining:1')
    assert len(provider.calls)==1


def test_mining_unknown_accounting_stops_the_serial_run(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
    from omega_engine_woland.infrastructure.providers import operad_pre_miner as miners
    gateway, provider = make_gateway(tmp_path, answer='candidate', cost=None, max_calls=12)
    report=miners.run_operad_pre_miner_swarm(preferred_models=['vendor/model'],
        gateway=gateway, task_id='mining', max_tokens=256)
    assert len(provider.calls)==1 and report.total_cost_usd is None
    assert report.miner_results[0].status=='REFUSED'
    assert report.miner_results[0].pfp_turn['provider_wire']
    assert all(row.status=='NOT_RUN' for row in report.miner_results[1:])


def test_serial_miner_report_retains_checked_unverified_proposals(tmp_path):
    from omega_engine_pfp.tests.test_pilot_matrix_pfp import make_gateway
    from omega_engine_woland.infrastructure.providers import operad_pre_miner as miners
    gateway, provider = make_gateway(tmp_path, answer='candidate', max_calls=12)
    report=miners.run_operad_pre_miner_swarm(preferred_models=['vendor/model'],
        gateway=gateway, task_id='mining', max_tokens=256)
    assert len(provider.calls)==10
    assert all(row.status=='UNVERIFIED' and row.pfp_turn['pfp']['schema_valid']
               for row in report.miner_results)
    assert len({json.loads(call.user)['attempt_id'] for call in provider.calls})==10


def test_build_10_mub6_miner_swarm_structure():
    roles = build_10_mub6_miner_swarm(["mock_model_1", "mock_model_2"])
    assert len(roles) == 10
    layers = {r.target_layer for r in roles}
    assert "Layer 0 (Environment)" in layers
    assert "Layer 1 (TreeSkeleton)" in layers
    assert "Layer 2 (SpanTable)" in layers
    assert "Antibodies / Immunization" in layers
    assert "Patterns / Anti-Patterns" in layers
    assert "Patterns / Helpful Patterns" in layers
    assert "Pre-Scan / Failure Forecast" in layers


def test_synthesize_operad_prompt_contains_all_layers():
    sample_results = [
        MinerResult("miner_01", "Env", "Layer 0 (Environment)", "model_a", "Ring: Q[x]/<x^5>", 0.1, "PASS"),
        MinerResult("miner_03", "Tree", "Layer 1 (TreeSkeleton)", "model_b", "Op_1 -> Op_2", 0.1, "PASS"),
        MinerResult("miner_08", "Span", "Layer 2 (SpanTable)", "model_c", '{"overlap": "1/6"}', 0.1, "PASS"),
        MinerResult("miner_05", "Ab", "Antibodies / Immunization", "model_d", "beta_paratope_unblock", 0.1, "PASS"),
        MinerResult("miner_10", "PreScan", "Pre-Scan / Failure Forecast", "model_e", "Failure at composite step", 0.1, "PASS"),
    ]
    prompt = synthesize_operad_prompt("MUB-6 Target A4", sample_results)
    assert "MUB-6 Target A4" in prompt
    assert "AuthorityEffect: None." in prompt
    assert "LAYER 0: ENVIRONMENT" in prompt
    assert "LAYER 1: COMPOSITE MORPHISM TREE SKELETON" in prompt
    assert "LAYER 2: SPANTABLE INVARIANTS" in prompt
    assert "PRE-MINED IMMUNE FENCE" in prompt
    assert "PRE-SCAN OBSTRUCTION PROFILE" in prompt
    assert "Ring: Q[x]/<x^5>" in prompt
    assert "Op_1 -> Op_2" in prompt
    assert '{"overlap": "1/6"}' in prompt
