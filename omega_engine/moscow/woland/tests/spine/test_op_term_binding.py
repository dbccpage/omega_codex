"""Operation binding at the actual preparation/reply boundary."""

import json
from copy import deepcopy

import pytest

from omega_engine_woland.infrastructure.operad_binding import bind_retinue_plan, validate_operation_binding
from omega_engine_woland.infrastructure.teamwork_retinue import load_retinue_plan
from omega_engine_woland.use_cases.teamwork import RETINUE_ROLE_ORDER, RetinuePlan, TeamworkAction
from omega_engine_woland.use_cases.teamwork_pfp import prepare_teamwork_turn, check_teamwork_reply


def action_for(role):
    plan = bind_retinue_plan(load_retinue_plan())
    step = next(step for step in plan.steps if step.role_id == role)
    return TeamworkAction(action_id='bound-action', objective='Review this bounded artifact',
        instructions=step.role, kind='build', role_id=role, initial_task_id='task',
        operation_binding=step.operation_binding)


@pytest.fixture
def native_spy(monkeypatch):
    from omega_engine.moscow.operads.skill_operad.resolver import native_runtime
    calls = []
    def validate(inventory, wire, **kwargs):
        calls.append(wire)
        from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import wire_term
        wire_term(wire, {op.op_id: op for skill in inventory.skills for op in skill.ops})
        return {'status': 'VALID', 'term_id': 't' * 64, 'inventory_sha256': 'i' * 64,
            'operation_ids': [wire.op], 'leaves': ['State'],
            'guards': [guard.model_dump() for skill in inventory.skills for guard in skill.anti_ops]}
    monkeypatch.setattr(native_runtime, 'native_validate', validate)
    return calls


@pytest.mark.parametrize('role', RETINUE_ROLE_ORDER)
def test_each_role_has_a_checked_term_before_dispatch(role, native_spy):
    action = action_for(role)
    result = validate_operation_binding(action.operation_binding, role_id=role)
    assert result['operation_ids'] == ['woland.' + role]
    assert native_spy


def test_changed_role_or_source_refuses_before_native_dispatch(native_spy):
    action = action_for('jeremy')
    for mutation in ('role', 'source'):
        binding = deepcopy(action.operation_binding)
        if mutation == 'role':
            binding['role_id'] = 'woland'
        else:
            name = next(iter(binding['source_sha256']))
            binding['source_sha256'][name] = '0' * 64
        with pytest.raises(ValueError, match='OPERATION_'):
            prepare_teamwork_turn(action.model_copy(update={'operation_binding': binding}))
    assert native_spy == []


def test_invalid_term_never_becomes_prepared_provider_request(native_spy):
    action = action_for('jeremy')
    binding = deepcopy(action.operation_binding)
    binding['op_term']['args'] = ['Code']
    with pytest.raises(Exception, match='[Cc]olor|colour|port'):
        prepare_teamwork_turn(action.model_copy(update={'operation_binding': binding}))


def test_actual_checked_reply_records_executed_operation_and_guard(native_spy):
    action = action_for('jeremy')
    turn = prepare_teamwork_turn(action)
    reply = {key: turn.binding[key] for key in ('task_id', 'attempt_id', 'input_sha256')}
    reply['answer'] = 'A bounded candidate'
    observation = check_teamwork_reply(action, turn, json.dumps(reply).encode(), worker='fixture')
    execution = observation.metadata['operation_execution']
    assert execution['executed_operation_ids'] == ['woland.jeremy']
    assert execution['executed_guard_ids'] == ['woland.jeremy.input']
    assert execution['input_sha256'] == turn.binding['input_sha256']
    assert observation.metadata['host_tools_executed'] is False


def test_legacy_roster_wire_keeps_omitted_binding():
    plan = load_retinue_plan()
    assert plan.schema_version == 'omega.woland.retinue-plan.v1'
    assert all('operation_binding' not in step for step in plan.model_dump(mode='json')['steps'])


def test_mistyped_term_refuses_during_plan_construction():
    plan = bind_retinue_plan(load_retinue_plan()).model_dump(mode='json')
    plan['steps'][5]['operation_binding']['op_term']['args'] = ['Code']
    with pytest.raises(Exception, match='[Cc]olor|colour|port'):
        RetinuePlan.model_validate(plan)


def test_required_binding_cannot_be_removed_before_preparation(native_spy):
    action = action_for('jeremy').model_copy(update={
        'operation_required': True, 'operation_binding': None})
    with pytest.raises(ValueError, match='RETINUE_OPERATION_BINDING_REQUIRED'):
        prepare_teamwork_turn(action)
    assert native_spy == []


def test_guard_or_host_binding_substitution_refuses(native_spy):
    action = action_for('jeremy')
    binding = deepcopy(action.operation_binding)
    binding['inventory']['skills'][0]['anti_ops'] = []
    with pytest.raises(ValueError, match='OPERATION_ADAPTER_INVALID'):
        prepare_teamwork_turn(action.model_copy(update={'operation_binding': binding}))
    assert native_spy == []


def test_research_adapter_cannot_impersonate_retinue_role(native_spy):
    from omega_engine_woland.infrastructure.operad_binding import operation_binding
    action = action_for('jeremy').model_copy(update={
        'operation_binding': operation_binding('jeremy', 'v1', adapter='research')})
    with pytest.raises(ValueError, match='OPERATION_ADAPTER_INVALID'):
        prepare_teamwork_turn(action)
    assert native_spy == []


def test_real_native_validates_role_and_rejects_wrong_colour():
    import os
    if not os.environ.get('OMEGA_SYMBOL_GAME_HOST'):
        pytest.skip('fresh native operad host not selected')
    action = action_for('jeremy')
    result = validate_operation_binding(action.operation_binding, role_id='jeremy')
    assert result['operation_ids'] == ['woland.jeremy']
    bad = deepcopy(action.operation_binding)
    bad['op_term']['args'] = ['Code']
    with pytest.raises(ValueError):
        validate_operation_binding(bad, role_id='jeremy')
