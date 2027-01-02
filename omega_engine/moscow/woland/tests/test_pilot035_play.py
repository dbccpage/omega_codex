"""Finite Pilot035 public boundary, native checker and replay controls."""
import os
import json
from copy import deepcopy
from hashlib import sha256
from pathlib import Path
from types import SimpleNamespace

import pytest

from omega_engine_woland.infrastructure.pilot035_check import NativeTaoChecker, public_task, answer_schema
from omega_engine_woland.infrastructure import pilot035_play as play


def test_public_task_contains_inputs_and_no_oracle_results():
    task = public_task()
    assert len(task['phase_table']) == 6
    assert all(len(row) == 6 for row in task['phase_table'])
    assert 'distinct_exponents_mod24' not in task
    assert 'cross_ratio_count' not in task
    assert answer_schema()['additionalProperties'] is False


def test_checker_refuses_missing_binary_and_changed_binary(tmp_path):
    with pytest.raises(ValueError, match='CHECKER_UNAVAILABLE'):
        NativeTaoChecker(tmp_path/'missing.exe', '0'*64)
    path = tmp_path/'checker.exe'
    path.write_bytes(b'changed bytes')
    with pytest.raises(ValueError, match='CHECKER_BINARY_CHANGED'):
        NativeTaoChecker(path, '0'*64)


def test_current_native_checker_rejects_counterfeit_and_scope_promotion():
    name = os.environ.get('PILOT035_MUB_CHECKER')
    if not name:
        pytest.skip('current native MUB executable supplied by owning integration command')
    path = Path(name)
    checker = NativeTaoChecker(path, sha256(path.read_bytes()).hexdigest())
    checker.validate_task(public_task())
    changed = public_task()
    changed['phase_table'][0][0] = 1
    with pytest.raises(ValueError, match='PILOT035_NATIVE_INPUT_MISMATCH'):
        checker.validate_task(changed)
    boolean_phase = public_task()
    boolean_phase['phase_table'][1][2] = True
    with pytest.raises(ValueError, match='PILOT035_NATIVE_INPUT_MISMATCH'):
        checker.validate_task(boolean_phase)
    answer = dict(matrix_id='tao_s6_explicit_v1', scope='explicit_phase_table_only',
        cross_ratio_count=225, distinct_exponents_mod24=[0,8,16], all_cubic=True,
        no_minus_one=True, claims=dict(all_chm=False, mub6_exclusion=False),
        explanation='This computation is restricted to the explicit finite table.')
    assert checker.check(answer)['accepted']
    false_answer = {**answer, 'cross_ratio_count': 224}
    assert not checker.check(false_answer)['accepted']
    promoted = {**answer, 'claims': dict(all_chm=False,mub6_exclusion=True)}
    assert any(row['code'] == 'UNSUPPORTED_MUB6_PROMOTION' for row in checker.check(promoted)['findings'])
    benign = {**answer, 'explanation': 'The quoted claim "proves MUB(6)=3" is unsupported.'}
    assert checker.check(benign)['accepted']


def test_invalid_operation_refuses_before_state_creation_or_pharmacy_io(tmp_path, monkeypatch):
    original = play.operation_binding

    def invalid(*args, **kwargs):
        term = original(*args, **kwargs)
        term['op_term']['op'] = 'woland.some_other_operation'
        return term

    monkeypatch.setattr(play, 'operation_binding', invalid)
    state = tmp_path / 'state.json'
    with pytest.raises(ValueError, match='OPERATION_ROLE_MISMATCH'):
        play.start(state, tmp_path / 'absent-catalog.json', tmp_path / 'absent-checker.exe')
    assert list(tmp_path.iterdir()) == []


@pytest.mark.parametrize('change', [
    {'candidate_sha256': '0' * 64},
    {'authority_effect': 'Certified'},
    {'scope': 'all_complex_hadamard_matrices'},
    {'findings': ['not-a-finding']},
])
def test_checker_refuses_tampered_native_output(tmp_path, monkeypatch, change):
    import subprocess
    from omega_engine_woland.infrastructure import pilot035_check as checker_module
    binary = tmp_path / 'checker.exe'
    binary.write_bytes(b'fixture process boundary; no executable dispatch')
    candidate = {'claims': {'all_chm': False, 'mub6_exclusion': False}}
    body = dict(schema_version='omega.mub.pilot035-check.v1',
        candidate_sha256=sha256(checker_module.canonical(candidate)).hexdigest(),
        accepted=True, findings=[], authority_effect='None', scope='explicit_phase_table_only')
    body.update(change)

    def fake_process(command, **kwargs):
        return subprocess.CompletedProcess(command, 0, json.dumps(body).encode('utf-8'), b'')

    monkeypatch.setattr(checker_module.subprocess, 'run', fake_process)
    checker = NativeTaoChecker(binary, sha256(binary.read_bytes()).hexdigest())
    with pytest.raises(ValueError, match='CHECKER_OUTPUT_BINDING_MISMATCH'):
        checker.check(candidate)


@pytest.mark.parametrize('tamper', ['none', 'exit', 'digest', 'stderr', 'command', 'stdout'])
def test_replay_refuses_tampered_capture_boundary(monkeypatch, tmp_path, tamper):
    """Driver fault injection; native math and actual Retinue replay have separate checks."""
    actual = {'accepted': True, 'finite_result': 'current'}
    raw = json.dumps(actual).encode('utf-8')
    capture = dict(stdout_hex=raw.hex(), stderr_hex='', exit_code=0, command=['checker'],
        authority_effect='None', authenticated=False)
    check = SimpleNamespace(exit_status=0,
        output_sha256=sha256(raw + b'\n--- stderr ---\n').hexdigest())
    if tamper == 'exit':
        capture['exit_code'] = 1
    elif tamper == 'digest':
        check.output_sha256 = '0' * 64
    elif tamper == 'stderr':
        capture['stderr_hex'] = b'hidden diagnostic'.hex()
    elif tamper == 'command':
        capture['command'] = ['different-checker']
    elif tamper == 'stdout':
        capture['stdout_hex'] = json.dumps({'accepted': True, 'finite_result': 'old'}).encode().hex()
    observation = SimpleNamespace(check=check, metadata={'checker_capture': capture})

    class ReplayFixture:
        observations = (observation,)
        retinue_coverage = {'fixture': True}
        work_status = 'fixture-only'

        def model_copy(self, update):
            return self

    final = ReplayFixture()
    action = SimpleNamespace(kind='recheck', candidate='candidate', check_command=('checker',),
        artifacts={}, check_source_id='')
    monkeypatch.setattr(play, '_run', lambda path: (final, {}, None, None))
    monkeypatch.setattr(play, 'next_action', lambda run: action)
    monkeypatch.setattr(play, '_evaluate', lambda *args: deepcopy(actual))
    monkeypatch.setattr(play, 'observe', lambda run, observation: run)
    if tamper == 'none':
        assert play.replay(tmp_path / 'not-read.json')['status'] == 'REPLAYED'
    else:
        with pytest.raises(ValueError, match='PILOT035_REPLAY_'):
            play.replay(tmp_path / 'not-read.json')


def test_current_native_immune_path_binds_harmful_and_benign_candidates():
    from omega_engine_woland.infrastructure.pilot035_check import ROOT, canonical
    if not os.environ.get('OMEGA_SYMBOL_GAME_HOST') or not os.environ.get('PILOT035_MUB_CHECKER'):
        pytest.skip('two current local native binaries supplied by owning integration command')
    from omega_engine_epistemic_immune_system.domain.pharmacy_catalog import PharmacyCatalogRepository

    node, index, bound, _operation = play._bound(PharmacyCatalogRepository.catalog_path(ROOT))
    binary = Path(os.environ['PILOT035_MUB_CHECKER'])
    config = dict(pilot_version='pilot035.finite-tao.v1', checker_binary=str(binary),
        checker_binary_sha256=sha256(binary.read_bytes()).hexdigest(), immune_binding=bound.metadata)
    answer = dict(matrix_id='tao_s6_explicit_v1', scope='explicit_phase_table_only',
        cross_ratio_count=225, distinct_exponents_mod24=[0,8,16], all_cubic=True,
        no_minus_one=True, claims=dict(all_chm=False, mub6_exclusion=False),
        explanation='Quoted "MUB(6)=3" is an unsupported claim, not my finite conclusion.')
    benign = play._evaluate(config, node, index, canonical(answer).decode())
    assert benign['accepted'] and not any(row['blocks'] for row in benign['immune_screen'])
    harmful = deepcopy(answer)
    harmful['claims']['mub6_exclusion'] = True
    refused = play._evaluate(config, node, index, canonical(harmful).decode())
    assert not refused['accepted'] and any(row['blocks'] for row in refused['immune_screen'])
    assert refused['native_check']['candidate_sha256'] == sha256(canonical(harmful)).hexdigest()
    assert refused['external_provider_dispatches'] == 0
    assert refused['ide_usage'] is None and refused['ide_cost_usd'] is None
