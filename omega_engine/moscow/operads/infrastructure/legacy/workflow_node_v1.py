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
class WorkflowNodeV1:
    """Typed domain node in a workflow pipeline."""

    node_id: str
    slot: int
    operation_id: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.node_id, "WorkflowNodeV1.node_id")
        if type(self.slot) is not int or self.slot < 0:
            raise ValueError("slot must be a non-negative int")
        _validate_name(self.operation_id, "WorkflowNodeV1.operation_id")
        _validate_authority_none(self.authority_effect, "WorkflowNodeV1")

    def to_dict(self) -> dict[str, Any]:
        return {
            "node_id": self.node_id,
            "slot": self.slot,
            "operation": self.operation_id,
            "authority_effect": self.authority_effect,
        }
