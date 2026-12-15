"""Declared task applicability never changes a missing required witness to PASS."""
import json
import hashlib
import os
from pathlib import Path
import sys
import tempfile

import pytest

from omega_engine_woland.domain.native_gate_check import (
    NativeGateCheck, native_digest, validate_native_gate_receipt,
)
from omega_engine_woland.infrastructure.teamwork_intelligence_host import (
    bind_acceptance, bind_episode_admission, execute_host_action,
)
from omega_engine_woland.infrastructure.teamwork_native_gates import (
    bind_native_gate_check, execute_native_gates, replay_native_gate_reference,
)
from omega_engine_woland.infrastructure.teamwork_retinue import create_teamwork_run, run_hella_check
from omega_engine_woland.tests.teamwork_support import role_observation
from omega_engine_woland.use_cases.teamwork import next_action, observe

PHASES = ('native_intake', 'native_pre', 'native_post', 'native_learn_pre',
          'native_learn_post', 'native_finish')
URGENCY = 'PFP-IG-05-FALSE-URGENCY-DESENSITIZATION'
TRANSPORT = 'PFP-14-NATASHA'
BINARY = Path(os.environ.get('OMEGA_SYMBOL_GAME_HOST', 'target/oev1rc/debug/omega_symbol_game.exe'))


def software_scope():
    return {phase: ([URGENCY] if phase == 'native_intake' else [TRANSPORT, URGENCY])
            for phase in PHASES}


def scoped_run(tmp_path, scope, *, policy='require_pass'):
    checker = tmp_path / 'checker.py'
    checker.write_text('print("bounded original check")\n', encoding='utf-8')
    run = create_teamwork_run('Review the current software artifacts', run_id='task-scope',
        acceptance_check=bind_acceptance('scope.original.v1', (sys.executable, str(checker)),
                                        source_paths=(checker,)),
        native_gate_check=bind_native_gate_check(binary_path=BINARY, gate_scope=scope,
            policy=policy, receipt_directory=tmp_path / 'native'))
    return run.model_copy(update={'episode_binding': bind_episode_admission(run, tmp_path / 'episodes.sqlite3')})


@pytest.fixture(autouse=True)
def writable_temp(tmp_path, monkeypatch):
    monkeypatch.setattr(tempfile, 'tempdir', str(tmp_path))


def test_scope_is_bound_at_intake_and_absent_from_historical_wire():
    assert 'gate_scope' not in NativeGateCheck().model_dump(mode='json')
    selected = NativeGateCheck(gate_scope=software_scope())
    assert selected.model_dump(mode='json')['gate_scope'] == software_scope()


@pytest.mark.parametrize('missing_phase', ('native_post', 'native_learn_post', 'native_finish'))
def test_configured_observer_cannot_hide_in_an_unvisited_or_stale_checkpoint(missing_phase):
    from omega_engine_woland.domain.native_gate_check import NATIVE_GATE_IDS
    scope = software_scope()
    for phase in ('native_post', 'native_learn_post', 'native_finish'):
        scope[phase] = [gate for gate in NATIVE_GATE_IDS
                        if gate in (*scope[phase], 'PFP-22-RATSLAYER')]
    resource = dict(sandbox_binary_path='explicit-selected-host.exe', sandbox_binary_sha256='a'*64,
                    timeout_ms=1000, memory_limit_bytes=4096, max_output_bytes=4096)
    assert NativeGateCheck(gate_scope=scope, resource_check=resource).resource_check
    scope[missing_phase].remove('PFP-22-RATSLAYER')
    with pytest.raises(ValueError, match='NATIVE_GATE_SCOPE_EXCLUDES_CONFIGURED_OBSERVER'):
        NativeGateCheck(gate_scope=scope, resource_check=resource)


@pytest.mark.parametrize('change', ('missing_phase', 'unknown_phase', 'empty', 'unknown_gate', 'duplicate'))
def test_invalid_scope_refuses_before_native_or_provider_dispatch(change):
    scope = software_scope()
    if change == 'missing_phase':
        del scope['native_finish']
    elif change == 'unknown_phase':
        scope['imaginary_phase'] = [URGENCY]
    elif change == 'empty':
        scope['native_intake'] = []
    elif change == 'unknown_gate':
        scope['native_intake'] = ['pretend-pass']
    else:
        scope['native_intake'] = [URGENCY, URGENCY]
    with pytest.raises(ValueError, match='NATIVE_GATE_SCOPE'):
        NativeGateCheck(gate_scope=scope)


def test_actual_strict_intake_checks_only_declared_gates_and_replays(tmp_path):
    run = scoped_run(tmp_path, software_scope())
    run = observe(run, run_hella_check(next_action(run)))
    action = next_action(run)
    result = execute_native_gates(run, action)
    assert not result.blocked, result.summary
    reference = result.metadata['native_gate_receipt']
    assert reference['summary']['required'] == [URGENCY]
    assert reference['summary']['all_pass']
    assert reference['summary']['not_applicable'] and reference['summary']['deferred'] == [TRANSPORT]
    receipt = replay_native_gate_reference(action, reference)
    assert receipt['schema_version'] == 'woland.native-gate-batch.v2'
    assert len(receipt['results']) == 1 and receipt['transitions'] == []
    assert receipt['results'][0]['response']['result']['outcome']['can_authorize'] is False
    tampered = json.loads(json.dumps(receipt))
    tampered['applicability']['required'] = [TRANSPORT]
    tampered['receipt_sha256'] = native_digest({k: v for k, v in tampered.items() if k != 'receipt_sha256'})
    with pytest.raises(ValueError, match='NATIVE_GATE_SCOPE'):
        validate_native_gate_receipt(action, tampered)


def test_missing_explicitly_required_witness_still_holds_and_blocks(tmp_path):
    scope = software_scope()
    scope['native_intake'] = ['PFP-07-THE-MASTER', URGENCY]
    run = scoped_run(tmp_path, scope)
    run = observe(run, run_hella_check(next_action(run)))
    result = execute_native_gates(run, next_action(run))
    assert result.blocked
    summary = result.metadata['native_gate_summary']
    assert summary['outcomes']['PFP-07-THE-MASTER'] == 'HOLD'
    assert not summary['all_pass'] and 'PFP-07-THE-MASTER' not in summary['not_applicable']
    stopped = observe(run, result)
    assert stopped.work_status == 'blocked' and next_action(stopped).kind == 'ddc_store'


def test_declared_scope_cannot_be_changed_after_intake(tmp_path):
    from omega_engine_woland.infrastructure.teamwork_native_gates import validate_native_gate_context

    run = scoped_run(tmp_path, software_scope())
    run = observe(run, run_hella_check(next_action(run)))
    run = observe(run, execute_native_gates(run, next_action(run)))
    action = next_action(run)
    widened = software_scope()
    widened['native_intake'] = ['PFP-07-THE-MASTER', URGENCY]
    selection = NativeGateCheck.model_validate({**run.native_gate_check.model_dump(mode='json'),
                                                'gate_scope': widened})
    with pytest.raises(ValueError, match='NATIVE_GATE_SCOPE_CHANGED'):
        validate_native_gate_context(action.model_copy(update={'native_gate_check': selection}))


def test_unselected_supplied_witness_refuses_before_native_dispatch(tmp_path, monkeypatch):
    from omega_engine_woland.infrastructure import teamwork_native_gates as owner

    witness = tmp_path / 'witness.json'
    witness.write_text(json.dumps({'schema_version': 'woland.native-gate-witnesses.v1',
        'gates': {'PFP-07-THE-MASTER': {}}}), encoding='utf-8')
    run = scoped_run(tmp_path, software_scope())
    selection = bind_native_gate_check(binary_path=BINARY, gate_scope=software_scope(),
        witness_path=witness, policy='require_pass', receipt_directory=tmp_path/'witness-receipts')
    run = run.model_copy(update={'native_gate_check': selection})
    run = observe(run, run_hella_check(next_action(run)))
    monkeypatch.setattr(owner, '_host', lambda *a, **kw: pytest.fail('Must refuse before native dispatch'))
    result = execute_native_gates(run, next_action(run))
    assert result.blocked and 'NATIVE_GATE_WITNESS_OUTSIDE_SCOPE' in result.summary
    assert result.metadata['native_gate_summary']['outcomes'] == {}


def test_cli_refuses_duplicate_scope_keys_before_work(tmp_path, capsys):
    from omega_engine_woland.entrypoints.cli import main

    scope = tmp_path / 'scope.json'
    scope.write_bytes(b'{"native_intake":[],"native_intake":[]}')
    state = tmp_path / 'never-created.json'
    assert main(['teamwork', 'start', '--objective', 'Scoped task', '--state', str(state),
                 '--native-gate-scope', str(scope), '--checker-id', 'unused.v1',
                 '--check-command', sys.executable, '-c', 'raise SystemExit(0)']) == 2
    assert 'NATIVE_GATE_RAW_DUPLICATE_KEY' in capsys.readouterr().out
    assert not state.exists()


def test_full_fixture_workflow_keeps_scope_all_roles_and_original_checks(tmp_path):
    run = scoped_run(tmp_path, software_scope())
    batches = []
    while (action := next_action(run)) is not None:
        if action.communication == 'deterministic':
            result = run_hella_check(action)
        elif action.communication == 'pfp':
            artifacts = {}
            if action.kind == 'build':
                candidate = tmp_path / 'candidate.txt'
                candidate.write_bytes(b'fixture software change')
                artifacts[str(candidate)] = hashlib.sha256(candidate.read_bytes()).hexdigest()
            result = role_observation(action, content='fixture software change', artifacts=artifacts)
        else:
            result = execute_host_action(run, action, output_dir=tmp_path / 'retained')
        if action.kind == 'native_gates':
            assert not result.blocked, result.summary
            batches.append(result.metadata['native_gate_receipt']['summary'])
        run = observe(run, result)
    assert run.work_status == 'completed' and run.retinue_coverage['complete']
    assert len(batches) == 5 and all(batch['all_pass'] for batch in batches)
    assert batches[-1]['required'] == [TRANSPORT, URGENCY]
    assert run.continuation_status['evaluations_used'] == 2
