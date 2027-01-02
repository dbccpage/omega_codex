"""Application services and ports for the primitive swarm runtime."""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from .agent import BaseAgent
    from .factory import AgentFactory, SwarmFactory
    from .mutation_apply import ControlledEffectService, DecisionVerifier, MutationRefusedError, RepositoryTargetGuard
    from .n10_pilot import N10PilotCampaign, PilotError, ProposalWorkerTask, WorkerProposalResult, WorkerState
    from .observe_reuse_projection import ObserveReuseProjection, ProjectionModificationForbidden, ReuseRecommendation
    from .operator_projection import OperatorAuthorityViolation, OperatorProjection
    from .ports import Agent, AgentBuilder, AgentRuntime, AgentSelector, EventPublisher, MemoryPort, ModelPort, PolicyPort, Tool, ToolBroker, ToolBrokerBuilder
    from .swarm import CapabilitySelector, SequentialSwarm, SwarmOutcome

__all__ = ['Agent', 'AgentBuilder', 'AgentFactory', 'AgentRuntime', 'AgentSelector', 'BaseAgent', 'CapabilitySelector', 'ControlledEffectService', 'DecisionVerifier', 'EventPublisher', 'MemoryPort', 'ModelPort', 'MutationRefusedError', 'N10PilotCampaign', 'ObserveReuseProjection', 'OperatorAuthorityViolation', 'OperatorProjection', 'PilotError', 'PolicyPort', 'ProjectionModificationForbidden', 'ProposalWorkerTask', 'ReuseRecommendation', 'RepositoryTargetGuard', 'SequentialSwarm', 'SwarmFactory', 'SwarmOutcome', 'Tool', 'ToolBroker', 'ToolBrokerBuilder', 'WorkerProposalResult', 'WorkerState']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'BaseAgent': ('.agent', 'BaseAgent'),
    'AgentFactory': ('.factory', 'AgentFactory'),
    'SwarmFactory': ('.factory', 'SwarmFactory'),
    'ControlledEffectService': ('.mutation_apply', 'ControlledEffectService'),
    'DecisionVerifier': ('.mutation_apply', 'DecisionVerifier'),
    'MutationRefusedError': ('.mutation_apply', 'MutationRefusedError'),
    'RepositoryTargetGuard': ('.mutation_apply', 'RepositoryTargetGuard'),
    'N10PilotCampaign': ('.n10_pilot', 'N10PilotCampaign'),
    'PilotError': ('.n10_pilot', 'PilotError'),
    'ProposalWorkerTask': ('.n10_pilot', 'ProposalWorkerTask'),
    'WorkerProposalResult': ('.n10_pilot', 'WorkerProposalResult'),
    'WorkerState': ('.n10_pilot', 'WorkerState'),
    'ObserveReuseProjection': ('.observe_reuse_projection', 'ObserveReuseProjection'),
    'ProjectionModificationForbidden': ('.observe_reuse_projection', 'ProjectionModificationForbidden'),
    'ReuseRecommendation': ('.observe_reuse_projection', 'ReuseRecommendation'),
    'OperatorAuthorityViolation': ('.operator_projection', 'OperatorAuthorityViolation'),
    'OperatorProjection': ('.operator_projection', 'OperatorProjection'),
    'Agent': ('.ports', 'Agent'),
    'AgentBuilder': ('.ports', 'AgentBuilder'),
    'AgentRuntime': ('.ports', 'AgentRuntime'),
    'AgentSelector': ('.ports', 'AgentSelector'),
    'EventPublisher': ('.ports', 'EventPublisher'),
    'MemoryPort': ('.ports', 'MemoryPort'),
    'ModelPort': ('.ports', 'ModelPort'),
    'PolicyPort': ('.ports', 'PolicyPort'),
    'Tool': ('.ports', 'Tool'),
    'ToolBroker': ('.ports', 'ToolBroker'),
    'ToolBrokerBuilder': ('.ports', 'ToolBrokerBuilder'),
    'CapabilitySelector': ('.swarm', 'CapabilitySelector'),
    'SequentialSwarm': ('.swarm', 'SequentialSwarm'),
    'SwarmOutcome': ('.swarm', 'SwarmOutcome'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
