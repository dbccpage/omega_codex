"""Application Service: Register Agent Identity.

AuthorityEffect: None.
"""

from __future__ import annotations

from omega_engine_governance.domain.shared_kernel.result import Err, Ok, Result
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import DomainInvariantError
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.agent_identity.agent_lineage import AgentLineage


def register_agent_identity(agent_id: str, agent_name: str, code_hash: Digest) -> Result[AgentLineage, DomainInvariantError]:
    """Register and validate a new agent identity returning Result."""
    try:
        ident = Identifier(agent_id)
        return Ok(AgentLineage(id=ident, agent_name=agent_name, code_hash=code_hash))
    except DomainInvariantError as e:
        return Err(e)
