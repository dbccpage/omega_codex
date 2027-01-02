"""Deterministic direct-call orchestration for a primitive agent swarm.

The queue runs its agents in order; the run then ends at the Woland terminal gate. The
swarm holds a governing-councils Woland swarm and runs one bout over the completed run;
the bout's routing terminal (or the refusal that stopped it) is part of the outcome.

AuthorityEffect: None.
"""

from __future__ import annotations

import asyncio
from collections import deque
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any, ClassVar

from omega_engine_operations.domain.rop.result import Err, Refusal
from omega_engine_woland.domain.specialization import SwarmSpecializationV1
from omega_engine_woland.use_cases.base_swarm.specializations import (
    OmegaEngineGoverningCouncilsSwarm,
)
from omega_engine_woland.use_cases.base_swarm.woland_swarm import (
    OmegaEngineWolandSwarm,
    SwarmBoutResultV1,
    bind_woland,
)

from ...domain.swarm_control import (
    AgentContext,
    AgentOutcome,
    DuplicateTask,
    NoAgentAvailable,
    RuntimeEvent,
    SwarmTaskLimitExceeded,
    Task,
)
from .ports import Agent, AgentSelector, EventPublisher


class CapabilitySelector:
    """Select the first stable agent advertising a task's capability."""

    def select(self, task: Task, agents: Sequence[Agent]) -> Agent:
        ordered = sorted(agents, key=lambda agent: agent.agent_id)
        if task.required_capability is None:
            if ordered:
                return ordered[0]
        else:
            for agent in ordered:
                if task.required_capability in agent.capabilities:
                    return agent
        raise NoAgentAvailable(
            f"NO_AGENT_FOR_CAPABILITY:{task.required_capability or 'default'}"
        )


@dataclass(frozen=True, slots=True)
class SwarmOutcome:
    run_id: str
    outcomes: Mapping[str, AgentOutcome]
    execution_order: tuple[str, ...]
    terminal: SwarmBoutResultV1 | None = None
    terminal_refusal: Refusal | None = None

    def __post_init__(self) -> None:
        object.__setattr__(
            self,
            "outcomes",
            MappingProxyType(dict(self.outcomes)),
        )

    @property
    def outputs(self) -> Mapping[str, Any]:
        return MappingProxyType(
            {
                task_id: outcome.output
                for task_id, outcome in self.outcomes.items()
                if outcome.output is not None
            }
        )


class SequentialSwarm:
    """Bounded supervisor queue; events observe but never route tasks."""

    SPECIALIZATION: ClassVar[SwarmSpecializationV1] = (
        OmegaEngineGoverningCouncilsSwarm.SPECIALIZATION
    )

    def __init__(
        self,
        agents: Sequence[Agent],
        selector: AgentSelector,
        events: EventPublisher,
        max_tasks: int = 64,
        *,
        woland: OmegaEngineWolandSwarm,
        fixture_gate: bool = True,
    ) -> None:
        if max_tasks <= 0:
            raise ValueError("max_tasks must be positive")
        if not agents:
            raise ValueError("a swarm requires at least one agent")
        ids = [agent.agent_id for agent in agents]
        if len(ids) != len(set(ids)):
            raise ValueError("agent identifiers must be unique within a swarm")
        self._woland = bind_woland(woland, self.SPECIALIZATION)
        self._fixture_gate = fixture_gate
        self._agents = tuple(agents)
        self._selector = selector
        self._events = events
        self._max_tasks = max_tasks

    async def run(
        self,
        initial_task: Task,
        context: AgentContext,
    ) -> SwarmOutcome:
        if context.task_id != initial_task.task_id:
            raise ValueError("initial context must belong to the initial task")

        await self._events.publish(
            RuntimeEvent(
                event_type="swarm.started",
                run_id=context.run_id,
                subject_id=context.run_id,
                payload={"initial_task_id": initial_task.task_id},
            )
        )
        queue = deque([initial_task])
        visited: set[str] = set()
        outcomes: dict[str, AgentOutcome] = {}
        execution_order: list[str] = []

        while queue:
            if len(visited) >= self._max_tasks:
                raise SwarmTaskLimitExceeded(
                    f"SWARM_TASK_LIMIT:{context.run_id}:{self._max_tasks}"
                )
            task = queue.popleft()
            if task.task_id in visited:
                raise DuplicateTask(f"DUPLICATE_TASK:{task.task_id}")
            visited.add(task.task_id)

            agent = self._selector.select(task, self._agents)
            execution_order.append(agent.agent_id)
            task_context = (
                context
                if task.task_id == initial_task.task_id
                else AgentContext(
                    run_id=context.run_id,
                    task_id=task.task_id,
                    metadata=context.metadata,
                )
            )
            outcome = await agent.run(task, task_context)
            outcomes[task.task_id] = outcome
            queue.extend(outcome.handoffs)

        objective = (
            f"Gate sequential swarm run {context.run_id}: {len(outcomes)} task(s) "
            f"completed by {', '.join(execution_order)}."
        )
        gated = await asyncio.to_thread(
            self._woland.run_bout, objective, context.run_id, fixture_mode=self._fixture_gate
        )
        terminal = None if isinstance(gated, Err) else gated.value
        refusal = gated.error if isinstance(gated, Err) else None
        await self._events.publish(
            RuntimeEvent(
                event_type="swarm.completed",
                run_id=context.run_id,
                subject_id=context.run_id,
                payload={
                    "task_count": len(outcomes),
                    # A gate that did not run reports its refusal code, not a terminal.
                    "routing_terminal": terminal.routing_terminal if terminal else None,
                    "gate_refusal": refusal.code if refusal else None,
                },
            )
        )
        return SwarmOutcome(
            run_id=context.run_id,
            outcomes=outcomes,
            execution_order=tuple(execution_order),
            terminal=terminal,
            terminal_refusal=refusal,
        )
