"""Retain detailed policy oracles while explicitly unpacking the public Results.

Boundary tests inspect Ok/Err directly. Existing policy tests use these helpers
so their original refusal-code/message and success-content assertions stay intact.
"""

from omega_engine_operations.domain.rop.result import Ok, Err
from omega_engine.moscow.operads.domain.domain_error import DomainError


def policy_value(result):
    assert isinstance(result, (Ok, Err)), "Public policy API must return the canonical Result"
    if isinstance(result, Err):
        assert isinstance(result.error, DomainError), "Policy errors must remain owned by OEOP"
        raise result.error
    return result.value


def compile_candidate_plan(*args, **kwargs):
    from omega_engine.moscow.operads.application.woland_candidate_plan import (
        compile_candidate_plan as compile_result,
    )

    return policy_value(compile_result(*args, **kwargs))


def select_candidate_plan(*args, **kwargs):
    from omega_engine.moscow.operads.application.woland_task_selection import (
        select_candidate_plan as select_result,
    )

    return policy_value(select_result(*args, **kwargs))


def compile_typed_workflow(*args, **kwargs):
    from omega_engine.moscow.operads.application.typed_workflow_compiler import (
        compile_typed_workflow as compile_result,
    )

    return policy_value(compile_result(*args, **kwargs))


def plan_workflow(*args, **kwargs):
    from omega_engine.moscow.operads.application.workflow_planner import plan_workflow as plan_result

    return policy_value(plan_result(*args, **kwargs))


def substitute(*args, **kwargs):
    from omega_engine.moscow.operads.domain.planar_substitution import substitute as substitute_result

    return policy_value(substitute_result(*args, **kwargs))


def associativity_witness(*args, **kwargs):
    from omega_engine.moscow.operads.domain.planar_substitution import (
        associativity_witness as witness_result,
    )

    return policy_value(witness_result(*args, **kwargs))
