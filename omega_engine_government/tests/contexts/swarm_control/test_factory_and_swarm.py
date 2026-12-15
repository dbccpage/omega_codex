"""Factory and deterministic supervisor-swarm behavior tests."""

from __future__ import annotations

import tempfile
import unittest

from omega_engine_governance.domain.swarm_control import (
    AgentContext,
    AgentSpec,
    ConfigurationError,
    Delegate,
    DuplicateTask,
    Finish,
    Task,
)
from omega_engine_governance.infrastructure.swarm_control.runtime_in_memory import (
    AgentClassBuilder,
    AllowAllPolicy,
    InMemoryEventPublisher,
    InMemoryMemory,
    InMemoryToolBrokerBuilder,
    StaticModel,
)
from omega_engine_governance.use_cases.swarm_control.agent import BaseAgent
from omega_engine_governance.use_cases.swarm_control.factory import (
    AgentFactory,
    SwarmFactory,
)
from omega_engine_governance.use_cases.swarm_control.swarm import CapabilitySelector


class RoutingAgent(BaseAgent):
    async def decide(self, task, context):
        del context
        if self.spec.kind == "supervisor":
            child_id = str(task.payload.get("child_id", "child-1"))
            return Delegate(
                Task(
                    task_id=child_id,
                    goal=f"execute: {task.goal}",
                    required_capability="worker",
                )
            )
        return Finish(f"{self.agent_id}:{task.goal}")


def _spec(
    agent_id: str,
    kind: str,
    capability: str,
) -> AgentSpec:
    return AgentSpec(
        agent_id=agent_id,
        kind=kind,
        model_ref="static",
        memory_ref="memory",
        policy_ref="allow",
        capabilities=(capability,),
    )


class FactoryAndSwarmTests(unittest.IsolatedAsyncioTestCase):
    def setUp(self) -> None:
        from omega_engine_woland.runtime import build_woland_swarm
        from omega_engine_woland.use_cases.base_swarm.specializations import (
            OmegaEngineGoverningCouncilsSwarm,
        )

        # The live service holds its learning-queue database open; Windows cannot delete it.
        root = tempfile.TemporaryDirectory(ignore_cleanup_errors=True)
        self.addCleanup(root.cleanup)
        self.woland = build_woland_swarm(OmegaEngineGoverningCouncilsSwarm, repo_root=root.name)
        self.events = InMemoryEventPublisher()
        self.memory = InMemoryMemory()
        self.factory = AgentFactory(
            builders={
                "supervisor": AgentClassBuilder(RoutingAgent),
                "worker": AgentClassBuilder(RoutingAgent),
            },
            models={"static": StaticModel(())},
            memories={"memory": self.memory},
            policies={"allow": AllowAllPolicy()},
            tools={},
            broker_builder=InMemoryToolBrokerBuilder(),
            events=self.events,
        )

    async def test_factory_builds_direct_call_supervisor_swarm(self) -> None:
        swarm = SwarmFactory(
            self.factory,
            CapabilitySelector(),
            self.events,
            woland=self.woland,
        ).create(
            (
                _spec("supervisor-1", "supervisor", "supervise"),
                _spec("worker-1", "worker", "worker"),
            )
        )
        root = Task(
            "root-1",
            "research question",
            required_capability="supervise",
        )

        result = await swarm.run(root, AgentContext("run-1", root.task_id))

        self.assertEqual(
            result.execution_order,
            ("supervisor-1", "worker-1"),
        )
        self.assertEqual(
            result.outputs["child-1"],
            "worker-1:execute: research question",
        )
        self.assertEqual(len(self.memory.records), 2)
        self.assertEqual(
            [event.event_type for event in self.events.events],
            [
                "swarm.started",
                "agent.started",
                "agent.delegated",
                "agent.started",
                "agent.completed",
                "swarm.completed",
            ],
        )
        # The run ends at the Woland terminal gate; a fixture bout never passes it.
        self.assertIsNone(result.terminal_refusal)
        self.assertNotEqual(result.terminal.routing_terminal, "CheckPassed")
        self.assertEqual(
            self.events.events[-1].payload["routing_terminal"],
            result.terminal.routing_terminal,
        )

    async def test_a_gate_that_cannot_run_reports_its_refusal_not_a_terminal(self) -> None:
        swarm = SwarmFactory(
            self.factory,
            CapabilitySelector(),
            self.events,
            woland=self.woland,
        ).create((_spec("worker-1", "worker", "worker"),))
        root = Task("root-1", "work", required_capability="worker")

        # A run id with a space is not a bout task key, so the gate refuses to run.
        result = await swarm.run(root, AgentContext("run 1", root.task_id))

        self.assertIsNone(result.terminal)
        self.assertEqual(result.terminal_refusal.code, "BOUT_REQUEST_INVALID")
        payload = self.events.events[-1].payload
        self.assertIsNone(payload["routing_terminal"])
        self.assertEqual(payload["gate_refusal"], "BOUT_REQUEST_INVALID")

    async def test_duplicate_handoff_task_is_refused(self) -> None:
        swarm = SwarmFactory(
            self.factory,
            CapabilitySelector(),
            self.events,
            woland=self.woland,
        ).create(
            (
                _spec("supervisor-1", "supervisor", "supervise"),
                _spec("worker-1", "worker", "worker"),
            )
        )
        root = Task(
            "root-1",
            "loop",
            payload={"child_id": "root-1"},
            required_capability="supervise",
        )

        with self.assertRaises(DuplicateTask):
            await swarm.run(root, AgentContext("run-1", root.task_id))

    def test_missing_component_reference_is_typed(self) -> None:
        spec = AgentSpec(
            agent_id="broken",
            kind="worker",
            model_ref="missing",
            memory_ref="memory",
            policy_ref="allow",
        )

        with self.assertRaisesRegex(
            ConfigurationError,
            "UNKNOWN_MODEL_REF:missing",
        ):
            self.factory.create(spec)


if __name__ == "__main__":
    unittest.main()
