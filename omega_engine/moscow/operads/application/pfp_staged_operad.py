"""Planar PFP stage declarations; execution stays with the host.

The host supplies its controller version, host stages and frame limit. This
module constructs declarations and does not authorize or execute a stage.
"""

from __future__ import annotations

from dataclasses import dataclass

from omega_engine.moscow.operads.skill_operad.skill_compiler.op_inventory import (
    AntiOpSpec,
    HostBinding,
    OpInventory,
    OpSpec,
    PfpTurnBinding,
    SkillDecomposition,
    Wire,
)


@dataclass(frozen=True)
class StagedOperadProfile:
    max_stage: int
    host_stages: frozenset[int]
    controller_version: str


def operation_id(stage: int) -> str:
    return f"pfp.staged.stage-{stage}.v1"


def validate_stages(stages: tuple[int, ...], *, profile: StagedOperadProfile) -> tuple[int, ...]:
    if (type(stages) is not tuple or not 1 <= len(stages) <= profile.max_stage
            or stages[0] != 1
            or any(type(stage) is not int or not 1 <= stage <= profile.max_stage for stage in stages)
            or any(a >= b for a, b in zip(stages, stages[1:]))):
        raise ValueError(
            "Native staged execution requires a strictly increasing stage tuple "
            f"from stage 1 (stages <= {profile.max_stage})"
        )
    return stages


def staged_wire(stages: tuple[int, ...], *, profile: StagedOperadProfile) -> Wire:
    wire = "State.StageFrame0"
    for stage in validate_stages(stages, profile=profile):
        wire = Wire(op=operation_id(stage), args=(wire,))
    return wire


def _host_binding(controller_bound: bool) -> HostBinding:
    return HostBinding(target=(
        "omega_engine_pfp/use_cases/execute_stage_pipeline.py::_EducationPipelineAdapter.execute_host_stage"
        if controller_bound else
        "omega_engine_pfp/domain/contracts/pfp_runtime.py::PfpPipelinePort.execute_host_stage"
    ))


def staged_inventory(stages: tuple[int, ...], *, profile: StagedOperadProfile,
                     controller_bound: bool = True) -> OpInventory:
    ops, guards = [], []
    for k, stage in enumerate(validate_stages(stages, profile=profile), start=1):
        source, target = f"State.StageFrame{k - 1}", f"State.StageFrame{k}"
        binding = (_host_binding(controller_bound) if stage in profile.host_stages
                   else PfpTurnBinding(role_id=f"pfp.stage.{stage}",
                       role_version=profile.controller_version if controller_bound else "unbound"))
        summary = (f"Canonical PFP stage {stage} with retained earlier results" if controller_bound
                   else f"Unbound PFP stage {stage} with retained earlier results")
        ops.append(OpSpec(op_id=operation_id(stage), summary=summary,
                          inputs=(source,), output=target, binding=binding))
        guards.append(AntiOpSpec(op_id=f"pfp.staged.frame-{k - 1}.v1",
            summary="Validate earlier results and honor existing stop decision",
            guards=operation_id(stage), slot=0, inspects=source, refusal="PFP_STAGE_STOPPED"))
    return OpInventory(schema_version="omega.oewas.op_inventory.v3",
        subcolours={"State": tuple(f"StageFrame{n}" for n in range(profile.max_stage + 1))},
        skills=(SkillDecomposition(skill_id="pfp-staged-operad", ops=tuple(ops), anti_ops=tuple(guards),
                                   wiring=staged_wire(stages, profile=profile)),))


def staged_host_step(stage: int, k: int, *, profile: StagedOperadProfile,
                     controller_bound: bool) -> tuple[OpInventory, Wire, str, str]:
    """Declare one host operation at its existing position in the stage frame."""
    if type(stage) is not int or stage not in profile.host_stages:
        raise ValueError("PFP_HOST_STAGE_REQUIRED")
    if type(k) is not int or not 1 <= k <= profile.max_stage:
        raise ValueError("PFP_STAGE_FRAME_OUT_OF_RANGE")
    source, target = f"State.StageFrame{k - 1}", f"State.StageFrame{k}"
    op_id = operation_id(stage)
    guard_id = f"pfp.staged.frame-{k - 1}.v1"
    wire = Wire(op=op_id, args=(source,))
    inventory = OpInventory(
        schema_version="omega.oewas.op_inventory.v3",
        subcolours={"State": tuple(f"StageFrame{n}" for n in range(profile.max_stage + 1))},
        skills=(SkillDecomposition(
            skill_id="pfp-staged-host-step",
            ops=(OpSpec(op_id=op_id, summary=f"Canonical PFP host stage {stage}",
                        inputs=(source,), output=target, binding=_host_binding(controller_bound)),),
            anti_ops=(AntiOpSpec(op_id=guard_id,
                                 summary="Validate earlier results before host stage execution",
                                 guards=op_id, slot=0, inspects=source, refusal="PFP_STAGE_STOPPED"),),
            wiring=wire,
        ),),
    )
    return inventory, wire, op_id, guard_id
