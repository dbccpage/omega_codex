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
class AgentSpecV1:
    """Agent functor and capability slice specification."""

    agent_id: str
    name: str
    description: str
    model: str
    licensed_skills: tuple[str, ...]
    licensed_colours: tuple[str, ...] = ()
    tools: tuple[str, ...] = ()
    standalone: bool = True
    file_path: str = ""
    source_digest: str = ""
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        _validate_name(self.agent_id, "AgentSpecV1.agent_id")
        if type(self.description) is not str:
            raise TypeError("description must be a str")
        if type(self.model) is not str:
            raise TypeError("model must be a str")
        if not isinstance(self.licensed_skills, tuple):
            object.__setattr__(self, "licensed_skills", tuple(self.licensed_skills))
        if not isinstance(self.licensed_colours, tuple):
            object.__setattr__(self, "licensed_colours", tuple(self.licensed_colours))
        if not isinstance(self.tools, tuple):
            object.__setattr__(self, "tools", tuple(self.tools))
        if self.source_digest:
            _validate_digest(self.source_digest, "AgentSpecV1.source_digest")
        _validate_authority_none(self.authority_effect, "AgentSpecV1")

    def to_dict(self) -> dict[str, Any]:
        return {
            "agent_id": self.agent_id,
            "name": self.name,
            "description": self.description,
            "model": self.model,
            "licensed_skills": list(self.licensed_skills),
            "licensed_colours": list(self.licensed_colours),
            "tools": list(self.tools),
            "standalone": self.standalone,
            "file_path": self.file_path,
            "source_digest": self.source_digest,
            "authority_effect": self.authority_effect,
        }
