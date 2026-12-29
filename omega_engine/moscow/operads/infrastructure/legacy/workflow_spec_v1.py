from __future__ import annotations

import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
from types import MappingProxyType
from typing import Any
from omega_engine.moscow.operads.domain.value_objects.authority import AuthorityEffect
from .models_support import (
    ADMITTED_COLOURS,
    ADMITTED_RESIDUAL,
    DECLARATION_COMPATIBILITY_DEFAULTED,
    DECLARATION_STATUSES,
    DECLARATION_STRICT_EXPLICIT,
    DIGEST_PATTERN,
    NAME_PATTERN,
    _validate_authority_none,
    _validate_digest,
    _validate_name,
    normalize_estate_path,
)
from .workflow_edge_v1 import WorkflowEdgeV1
from .workflow_node_v1 import WorkflowNodeV1


@dataclass(frozen=True)
class WorkflowSpecV1:
    """Typed workflow pipeline specification."""

    workflow_id: str
    name: str
    source_colours: tuple[str, ...]
    target_colour: str
    nodes: tuple[WorkflowNodeV1, ...]
    edges: tuple[WorkflowEdgeV1, ...] = ()
    file_path: str = ""
    source_digest: str = ""
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.workflow_id, "WorkflowSpecV1.workflow_id")
        if type(self.name) is not str:
            raise TypeError("name must be a str")
        if type(self.target_colour) is not str:
            raise TypeError("target_colour must be a str")
        if not isinstance(self.source_colours, tuple):
            object.__setattr__(self, "source_colours", tuple(self.source_colours))
        if not isinstance(self.nodes, tuple):
            object.__setattr__(self, "nodes", tuple(self.nodes))
        if not isinstance(self.edges, tuple):
            object.__setattr__(self, "edges", tuple(self.edges))
        if self.source_digest:
            _validate_digest(self.source_digest, "WorkflowSpecV1.source_digest")
        _validate_authority_none(self.authority_effect, "WorkflowSpecV1")

    @property
    def pipeline(self) -> tuple[WorkflowNodeV1, ...]:
        return self.nodes

    def to_dict(self) -> dict[str, Any]:
        return {
            "workflow_id": self.workflow_id,
            "name": self.name,
            "source_colours": list(self.source_colours),
            "target_colour": self.target_colour,
            "pipeline": [node.to_dict() for node in self.nodes],
            "edges": [edge.to_dict() for edge in self.edges],
            "file_path": self.file_path,
            "source_digest": self.source_digest,
            "authority_effect": self.authority_effect,
        }
