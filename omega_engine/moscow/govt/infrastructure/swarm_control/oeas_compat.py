"""Compatibility projections from the primitive runtime into canonical OEWOLAND.

The legacy objects remain supported. These functions copy explicit fields
into inert OEWOLAND packets/results and do not reinterpret legacy arbitrary
payloads as evidence.
"""

from __future__ import annotations

from omega_engine_woland.domain.stage_contracts import AgentResultV1, WorkPacketV1

from ...domain.swarm_control import AgentOutcome, Task


def project_task_to_work_packet(
    task: Task,
    *,
    scene_id: str,
    input_artifact_refs: tuple[str, ...],
    acceptance_criteria: tuple[str, ...],
    budget_units: int,
    evaluator_epoch_id: str,
) -> WorkPacketV1:
    if type(task) is not Task:
        raise TypeError("task must be exact legacy Task")
    return WorkPacketV1(
        task_key=task.task_id,
        scene_id=scene_id,
        objective=task.goal,
        input_artifact_refs=input_artifact_refs,
        acceptance_criteria=acceptance_criteria,
        budget_units=budget_units,
        evaluator_epoch_id=evaluator_epoch_id,
    )


def project_outcome_to_agent_result(
    outcome: AgentOutcome,
    *,
    trust_domain: str,
    scene_id: str,
    work_packet_id: str,
    status: str,
    candidate_ids: tuple[str, ...] = (),
    challenge_ids: tuple[str, ...] = (),
    artifact_refs: tuple[str, ...] = (),
    residual_codes: tuple[str, ...] = (),
    causal_parent_ids: tuple[str, ...] = (),
) -> AgentResultV1:
    if type(outcome) is not AgentOutcome:
        raise TypeError("outcome must be exact legacy AgentOutcome")
    return AgentResultV1(
        agent_id=outcome.agent_id,
        trust_domain=trust_domain,
        scene_id=scene_id,
        work_packet_id=work_packet_id,
        status=status,
        candidate_ids=candidate_ids,
        challenge_ids=challenge_ids,
        artifact_refs=artifact_refs,
        residual_codes=residual_codes,
        causal_parent_ids=causal_parent_ids,
    )


__all__ = ["project_outcome_to_agent_result", "project_task_to_work_packet"]
