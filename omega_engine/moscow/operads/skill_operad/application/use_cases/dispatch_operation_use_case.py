"""DispatchOperationUseCase: Resolves and validates operadic operation dispatch.

AuthorityEffect: None.
"""

from __future__ import annotations
from pathlib import Path
from typing import List, Optional, Tuple
from omega_engine.moscow.operads.domain.domain_error import DomainError
from omega_engine.moscow.operads.domain.operad.operad_repository_error import OperadRepositoryError
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.operad.operad import ColouredOperad
from ...domain.ports import OperadRepositoryPort
from ..dto.operad_dto import DispatchResultDTO


class DispatchOperationUseCase:
    """Application use case for resolving and validating operation dispatch."""

    def __init__(self, repository: OperadRepositoryPort) -> None:
        self.repository = repository
        self._operad: Optional[ColouredOperad] = None

    def _get_operad(self) -> Result[ColouredOperad, DomainError]:
        if self._operad is None:
            loaded = self.repository.load_operad()
            if loaded.is_err:
                return loaded
            units = loaded.value.ensure_units()
            if units.is_err:
                return units
            self._operad = loaded.value
        return Ok(self._operad)

    def resolve_operation(self, op_id: str) -> Result[DispatchResultDTO, DomainError]:
        loaded = self._get_operad()
        if loaded.is_err:
            return loaded
        operad = loaded.value
        if op_id not in operad.operations:
            return Err(
                OperadRepositoryError(f"Operation '{op_id}' is not registered in the operad.")
            )
        op = operad.operations[op_id]
        dto = DispatchResultDTO(
            op_id=op.op_id.value,
            is_resolved=True,
            source_colours=tuple((c.name for c in op.source)),
            target_colour=op.target.name,
            detail=f"Resolved registered operation '{op_id}' with arity {op.arity}.",
            authority_effect="None",
        )
        return Ok(dto)

    def validate_agent_dispatch(
        self, agent_id: str, op_id: str
    ) -> Result[DispatchResultDTO, DomainError]:
        loaded = self._get_operad()
        if loaded.is_err:
            return loaded
        operad = loaded.value
        slices = self.repository.load_agent_capability_slices()
        if slices.is_err:
            return slices
        slices_data = slices.value
        agents = slices_data.get("agents", {})
        if agent_id not in agents:
            return Err(
                OperadRepositoryError(f"Agent '{agent_id}' has no declared capability slice.")
            )
        licensed = set(agents[agent_id].get("licensed_skills", []))
        if op_id not in licensed:
            return Err(
                OperadRepositoryError(
                    f"Agent '{agent_id}' is not licensed to execute operation '{op_id}'."
                )
            )
        return self.resolve_operation(op_id)
