"""Pure domain surface for Omega Engine Agentic Swarm."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .canonical import (
        AUTHORITY_EFFECT_NONE,
        canonical_json_bytes,
        semantic_id,
        strict_json_loads,
    )
    from .evaluation import (
        EvaluatorEpochV1,
        ProgressMeasureV1,
        StopConditionV1,
        ValuationReceiptV1,
    )
    from .genealogy import (
        AntibodyEntryV1,
        CemeteryHeadstoneV1,
        GenealogyEntryV1,
    )
    from .packets import (
        AgentResultV1,
        CandidateProposalV1,
        ChallengeV1,
        LicensedWorkflowPlanV1,
        MetaSkillPolicyV1,
        WorkPacketV1,
    )
    from .run import (
        CandidateSelectionProposalV1,
        SceneVisitV1,
        SwarmRunReceiptV1,
        SwarmRunStateV1,
    )
    from .stage_ports import (
        AntibodyStorePort,
        CemeterySink,
        ContinuationPortV1,
        ContinueDecisionKindV1,
        ContinueDecisionV1,
        DdaSink,
        DdcSink,
        EventPortV1,
        GenealogyStorePort,
        HostPortV1,
        MemoryPortV1,
        ModelPortV1,
        RunStateStorePort,
        SchedulerPortV1,
        SeatPortV1,
        SgtSink,
        SkillPortV1,
        ToolPortV1,
        UnsSink,
        UtsSink,
        ValuatorPortV1,
    )
    from .topology import (
        NodeAssignmentV1,
        SceneGraphV1,
        SceneSpecV1,
        SceneTransitionV1,
        SeatRequirementV1,
        SwarmCompositionV1,
        SwarmDefinitionV1,
        SwarmProfileV1,
        validate_swarm_composition,
    )

__all__ = [
    "AUTHORITY_EFFECT_NONE",
    "AgentResultV1",
    "AntibodyEntryV1",
    "AntibodyStorePort",
    "CandidateProposalV1",
    "CandidateSelectionProposalV1",
    "CemeteryHeadstoneV1",
    "CemeterySink",
    "ChallengeV1",
    "ContinuationPortV1",
    "ContinueDecisionKindV1",
    "ContinueDecisionV1",
    "DdaSink",
    "DdcSink",
    "EvaluatorEpochV1",
    "EventPortV1",
    "GenealogyEntryV1",
    "GenealogyStorePort",
    "HostPortV1",
    "LicensedWorkflowPlanV1",
    "MemoryPortV1",
    "MetaSkillPolicyV1",
    "ModelPortV1",
    "NodeAssignmentV1",
    "ProgressMeasureV1",
    "RunStateStorePort",
    "SceneGraphV1",
    "SceneSpecV1",
    "SceneTransitionV1",
    "SceneVisitV1",
    "SchedulerPortV1",
    "SeatPortV1",
    "SeatRequirementV1",
    "SgtSink",
    "SkillPortV1",
    "StopConditionV1",
    "SwarmCompositionV1",
    "SwarmDefinitionV1",
    "SwarmProfileV1",
    "SwarmRunReceiptV1",
    "SwarmRunStateV1",
    "ToolPortV1",
    "UnsSink",
    "UtsSink",
    "ValuationReceiptV1",
    "ValuatorPortV1",
    "WorkPacketV1",
    "canonical_json_bytes",
    "semantic_id",
    "strict_json_loads",
    "validate_swarm_composition",
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    "AUTHORITY_EFFECT_NONE": (".canonical", "AUTHORITY_EFFECT_NONE"),
    "canonical_json_bytes": (".canonical", "canonical_json_bytes"),
    "semantic_id": (".canonical", "semantic_id"),
    "strict_json_loads": (".canonical", "strict_json_loads"),
    "EvaluatorEpochV1": (".evaluation", "EvaluatorEpochV1"),
    "ProgressMeasureV1": (".evaluation", "ProgressMeasureV1"),
    "StopConditionV1": (".evaluation", "StopConditionV1"),
    "ValuationReceiptV1": (".evaluation", "ValuationReceiptV1"),
    "AntibodyEntryV1": (".genealogy", "AntibodyEntryV1"),
    "CemeteryHeadstoneV1": (".genealogy", "CemeteryHeadstoneV1"),
    "GenealogyEntryV1": (".genealogy", "GenealogyEntryV1"),
    "AgentResultV1": (".packets", "AgentResultV1"),
    "CandidateProposalV1": (".packets", "CandidateProposalV1"),
    "ChallengeV1": (".packets", "ChallengeV1"),
    "LicensedWorkflowPlanV1": (".packets", "LicensedWorkflowPlanV1"),
    "MetaSkillPolicyV1": (".packets", "MetaSkillPolicyV1"),
    "WorkPacketV1": (".packets", "WorkPacketV1"),
    "AntibodyStorePort": (".stage_ports", "AntibodyStorePort"),
    "CemeterySink": (".stage_ports", "CemeterySink"),
    "ContinuationPortV1": (".stage_ports", "ContinuationPortV1"),
    "ContinueDecisionKindV1": (".stage_ports", "ContinueDecisionKindV1"),
    "ContinueDecisionV1": (".stage_ports", "ContinueDecisionV1"),
    "DdaSink": (".stage_ports", "DdaSink"),
    "DdcSink": (".stage_ports", "DdcSink"),
    "EventPortV1": (".stage_ports", "EventPortV1"),
    "GenealogyStorePort": (".stage_ports", "GenealogyStorePort"),
    "HostPortV1": (".stage_ports", "HostPortV1"),
    "MemoryPortV1": (".stage_ports", "MemoryPortV1"),
    "ModelPortV1": (".stage_ports", "ModelPortV1"),
    "RunStateStorePort": (".stage_ports", "RunStateStorePort"),
    "SchedulerPortV1": (".stage_ports", "SchedulerPortV1"),
    "SeatPortV1": (".stage_ports", "SeatPortV1"),
    "SgtSink": (".stage_ports", "SgtSink"),
    "SkillPortV1": (".stage_ports", "SkillPortV1"),
    "ToolPortV1": (".stage_ports", "ToolPortV1"),
    "UnsSink": (".stage_ports", "UnsSink"),
    "UtsSink": (".stage_ports", "UtsSink"),
    "ValuatorPortV1": (".stage_ports", "ValuatorPortV1"),
    "CandidateSelectionProposalV1": (".run", "CandidateSelectionProposalV1"),
    "SceneVisitV1": (".run", "SceneVisitV1"),
    "SwarmRunReceiptV1": (".run", "SwarmRunReceiptV1"),
    "SwarmRunStateV1": (".run", "SwarmRunStateV1"),
    "NodeAssignmentV1": (".topology", "NodeAssignmentV1"),
    "SceneGraphV1": (".topology", "SceneGraphV1"),
    "SceneSpecV1": (".topology", "SceneSpecV1"),
    "SceneTransitionV1": (".topology", "SceneTransitionV1"),
    "SeatRequirementV1": (".topology", "SeatRequirementV1"),
    "SwarmCompositionV1": (".topology", "SwarmCompositionV1"),
    "SwarmDefinitionV1": (".topology", "SwarmDefinitionV1"),
    "SwarmProfileV1": (".topology", "SwarmProfileV1"),
    "validate_swarm_composition": (".topology", "validate_swarm_composition"),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __package__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))

