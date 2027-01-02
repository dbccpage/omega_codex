"""Dependency-inversion ports for the primitive swarm runtime."""

from __future__ import annotations

from collections.abc import Sequence
from dataclasses import dataclass
from typing import Protocol, runtime_checkable

from ...domain.swarm_control import (
    AgentContext,
    AgentOutcome,
    AgentSpec,
    MemoryRecord,
    Message,
    RuntimeEvent,
    Task,
    ToolCall,
    ToolResult,
)


@runtime_checkable
class ModelPort(Protocol):
    async def complete(
        self,
        messages: Sequence[Message],
        context: AgentContext,
    ) -> Message: ...


Model = ModelPort


@runtime_checkable
class Tool(Protocol):
    @property
    def name(self) -> str: ...

    async def invoke(
        self,
        call: ToolCall,
        context: AgentContext,
    ) -> ToolResult: ...


@runtime_checkable
class ToolBroker(Protocol):
    async def invoke(
        self,
        call: ToolCall,
        context: AgentContext,
    ) -> ToolResult: ...


@runtime_checkable
class MemoryPort(Protocol):
    async def recall(
        self,
        agent_id: str,
        task: Task,
        limit: int = 10,
    ) -> Sequence[Message]: ...

    async def remember(self, record: MemoryRecord) -> None: ...


Memory = MemoryPort


@runtime_checkable
class PolicyPort(Protocol):
    async def authorize(
        self,
        operation: str,
        subject: str,
        context: AgentContext,
    ) -> None: ...


Policy = PolicyPort


@runtime_checkable
class EventPublisher(Protocol):
    async def publish(self, event: RuntimeEvent) -> None: ...


EventPublisherPort = EventPublisher


@runtime_checkable
class Agent(Protocol):
    @property
    def agent_id(self) -> str: ...

    @property
    def capabilities(self) -> tuple[str, ...]: ...

    async def run(
        self,
        task: Task,
        context: AgentContext,
    ) -> AgentOutcome: ...


@runtime_checkable
class AgentSelector(Protocol):
    def select(self, task: Task, agents: Sequence[Agent]) -> Agent: ...


@dataclass(frozen=True, slots=True)
class AgentRuntime:
    model: ModelPort
    tools: ToolBroker
    memory: MemoryPort
    policy: PolicyPort
    events: EventPublisher


@runtime_checkable
class AgentBuilder(Protocol):
    def build(self, spec: AgentSpec, runtime: AgentRuntime) -> Agent: ...


@runtime_checkable
class ToolBrokerBuilder(Protocol):
    def build(self, tools: Sequence[Tool]) -> ToolBroker: ...


ToolBrokerBuilderPort = ToolBrokerBuilder
