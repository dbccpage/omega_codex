"""Behavior tests for the invariant-preserving base agent."""

from __future__ import annotations

import unittest
from collections import deque

from omega_engine_governance.domain.swarm_control import (
    AgentAction,
    AgentContext,
    AgentOutcome,
    AgentSpec,
    Finish,
    MemoryRecord,
    Message,
    OutcomeStatus,
    StepLimitExceeded,
    Task,
    ToolCall,
)
from omega_engine_governance.use_cases.swarm_control.agent import BaseAgent
from omega_engine_governance.use_cases.swarm_control.ports import AgentRuntime
from omega_engine_governance.infrastructure.swarm_control.runtime_in_memory import (
    AllowAllPolicy,
    CallableTool,
    InMemoryEventPublisher,
    InMemoryMemory,
    InMemoryToolBroker,
    StaticModel,
)


class ScriptedAgent(BaseAgent):
    def __init__(
        self,
        spec: AgentSpec,
        runtime: AgentRuntime,
        actions: tuple[AgentAction, ...],
    ) -> None:
        super().__init__(spec, runtime)
        self._actions = deque(actions)
        self.contexts: list[AgentContext] = []

    async def decide(
        self,
        task: Task,
        context: AgentContext,
    ) -> AgentAction:
        del task
        self.contexts.append(context)
        return self._actions.popleft()


def _spec(*, max_steps: int = 3) -> AgentSpec:
    return AgentSpec(
        agent_id="agent-1",
        kind="scripted",
        model_ref="model",
        memory_ref="memory",
        policy_ref="policy",
        tool_refs=("echo",),
        capabilities=("execute",),
        max_steps=max_steps,
    )


class BaseAgentTests(unittest.IsolatedAsyncioTestCase):
    async def asyncSetUp(self) -> None:
        async def echo(arguments, context):
            return f"{arguments['value']}@{context.task_id}"

        self.events = InMemoryEventPublisher()
        self.memory = InMemoryMemory()
        self.policy = AllowAllPolicy()
        self.runtime = AgentRuntime(
            model=StaticModel(()),
            tools=InMemoryToolBroker((CallableTool("echo", echo),)),
            memory=self.memory,
            policy=self.policy,
            events=self.events,
        )
        self.task = Task("task-1", "echo a value")
        self.context = AgentContext("run-1", self.task.task_id)

    async def test_tool_then_finish_records_memory_and_events(self) -> None:
        agent = ScriptedAgent(
            _spec(),
            self.runtime,
            (
                ToolCall("call-1", "echo", {"value": "hello"}),
                Finish("done"),
            ),
        )

        outcome = await agent.run(self.task, self.context)

        self.assertEqual(outcome.status, OutcomeStatus.COMPLETED)
        self.assertEqual(outcome.output, "done")
        self.assertEqual(agent.contexts[1].messages[-1].content, "hello@task-1")
        self.assertEqual(agent.contexts[1].messages[-1].name, "echo")
        self.assertEqual(len(self.memory.records), 1)
        self.assertEqual(
            [event.event_type for event in self.events.events],
            ["agent.started", "agent.completed"],
        )
        self.assertIn(("agent.run", "agent-1"), self.policy.authorizations)
        self.assertIn(
            ("tool.invoke:echo", "agent-1"),
            self.policy.authorizations,
        )

    async def test_step_limit_fails_closed_and_emits_failure(self) -> None:
        agent = ScriptedAgent(
            _spec(max_steps=1),
            self.runtime,
            (ToolCall("call-1", "echo", {"value": "hello"}),),
        )

        with self.assertRaises(StepLimitExceeded):
            await agent.run(self.task, self.context)

        self.assertEqual(
            [event.event_type for event in self.events.events],
            ["agent.started", "agent.failed"],
        )
        self.assertEqual(self.memory.records, [])

    async def test_memory_recall_is_scoped_to_the_requested_task(self) -> None:
        for task_id in ("task-1", "task-2"):
            outcome = AgentOutcome(
                agent_id="agent-1",
                task_id=task_id,
                status=OutcomeStatus.COMPLETED,
            )
            await self.memory.remember(
                MemoryRecord(
                    agent_id="agent-1",
                    task_id=task_id,
                    messages=(Message("user", f"context for {task_id}"),),
                    outcome=outcome,
                )
            )

        recalled = await self.memory.recall(
            "agent-1",
            Task("task-2", "second task"),
        )

        self.assertEqual(
            tuple(message.content for message in recalled),
            ("context for task-2",),
        )


if __name__ == "__main__":
    unittest.main()
