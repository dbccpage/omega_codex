from __future__ import annotations
import hashlib
import json
from collections.abc import Mapping, Sequence
from dataclasses import dataclass
from types import MappingProxyType
from typing import Any
from .models import (
    DECLARATION_STRICT_EXPLICIT,
    CatalogAntiSkillRefV1,
    EstateCatalogSnapshotV1,
    SkillOperationV1,
)
from .catalog_v2_support import (
    LIFECYCLE_STATES,
    SCHEMA_ESTATE_CATALOG_V2,
    SOURCE_ROLES,
    _authority_none,
    _integer,
    _sha256,
    _text,
    _tuple_text,
    canonical_json_bytes,
)


@dataclass(frozen=True)
class NodeAssignmentV1:
    workflow_id: str
    node_id: str
    operation_id: str
    agent_ids: tuple[str, ...]
    required_colours: tuple[str, ...]
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _text(self.workflow_id, "workflow_id")
        _text(self.node_id, "node_id")
        _text(self.operation_id, "operation_id")
        agents = _tuple_text(self.agent_ids, "agent_ids")
        if not agents:
            raise ValueError("node assignment requires at least one agent")
        object.__setattr__(self, "agent_ids", agents)
        object.__setattr__(
            self, "required_colours", _tuple_text(self.required_colours, "required_colours")
        )
        _authority_none(self.authority_effect)

    @property
    def key(self) -> str:
        return f"{self.workflow_id}:{self.node_id}"

    def to_dict(self) -> dict[str, Any]:
        return {
            "workflow_id": self.workflow_id,
            "node_id": self.node_id,
            "operation_id": self.operation_id,
            "agent_ids": list(self.agent_ids),
            "required_colours": list(self.required_colours),
            "authority_effect": self.authority_effect,
        }
