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


@dataclass(frozen=True)
class WorkflowEdgeV1:
    """Typed directed edge between workflow nodes."""

    from_node: str
    to_node: str
    colour: str

    def __post_init__(self) -> None:
        _validate_name(self.from_node, "WorkflowEdgeV1.from_node")
        _validate_name(self.to_node, "WorkflowEdgeV1.to_node")
        if type(self.colour) is not str or not self.colour:
            raise ValueError("WorkflowEdgeV1.colour must be a non-empty str")

    def to_dict(self) -> dict[str, str]:
        return {"from_node": self.from_node, "to_node": self.to_node, "colour": self.colour}
