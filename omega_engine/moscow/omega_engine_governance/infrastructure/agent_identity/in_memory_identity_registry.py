from __future__ import annotations

from dataclasses import dataclass, field

from omega_engine_governance.domain.agent_identity.agent_lineage import AgentLineage


@dataclass(slots=True)
class InMemoryIdentityRegistry:
    _agents: dict[str, AgentLineage] = field(default_factory=dict)

    def register(self, agent: AgentLineage) -> None:
        self._agents[agent.id.value] = agent

    def get(self, agent_id: str) -> AgentLineage | None:
        return self._agents.get(agent_id)
