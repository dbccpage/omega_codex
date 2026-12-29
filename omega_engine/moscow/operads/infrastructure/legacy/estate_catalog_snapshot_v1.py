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
from .agent_spec_v1 import AgentSpecV1
from .catalog_anti_skill_ref_v1 import CatalogAntiSkillRefV1
from .skill_spec_v1 import SkillSpecV1
from .workflow_spec_v1 import WorkflowSpecV1


@dataclass(frozen=True)
class EstateCatalogSnapshotV1:
    """Immutable snapshot of the entire WAS estate catalog."""

    snapshot_id: str
    skills: MappingProxyType[str, SkillSpecV1]
    agents: MappingProxyType[str, AgentSpecV1]
    workflows: MappingProxyType[str, WorkflowSpecV1]
    anti_skills: MappingProxyType[str, CatalogAntiSkillRefV1]
    snapshot_digest: str = ""
    authority_effect: str = "None"

    def __init__(
        self,
        snapshot_id: str,
        skills: Mapping[str, SkillSpecV1],
        agents: Mapping[str, AgentSpecV1],
        workflows: Mapping[str, WorkflowSpecV1],
        anti_skills: Mapping[str, CatalogAntiSkillRefV1],
        snapshot_digest: str = "",
        authority_effect: str = "None",
    ) -> None:
        _validate_name(snapshot_id, "EstateCatalogSnapshotV1.snapshot_id")
        object.__setattr__(self, "snapshot_id", snapshot_id)
        object.__setattr__(self, "skills", MappingProxyType(dict(skills)))
        object.__setattr__(self, "agents", MappingProxyType(dict(agents)))
        object.__setattr__(self, "workflows", MappingProxyType(dict(workflows)))
        object.__setattr__(self, "anti_skills", MappingProxyType(dict(anti_skills)))
        _validate_authority_none(authority_effect, "EstateCatalogSnapshotV1")
        object.__setattr__(self, "authority_effect", "None")
        payload = {
            "snapshot_id": snapshot_id,
            "skills": {k: v.to_dict() for k, v in sorted(self.skills.items())},
            "agents": {k: v.to_dict() for k, v in sorted(self.agents.items())},
            "workflows": {k: v.to_dict() for k, v in sorted(self.workflows.items())},
            "anti_skills": {k: v.to_dict() for k, v in sorted(self.anti_skills.items())},
        }
        raw = json.dumps(payload, sort_keys=True, separators=(",", ":")).encode("utf-8")
        computed_digest = f"sha256:{hashlib.sha256(raw).hexdigest()}"
        if snapshot_digest and snapshot_digest != computed_digest:
            raise ValueError("snapshot_digest does not match canonical catalog bytes")
        object.__setattr__(self, "snapshot_digest", computed_digest)

    def to_dict(self) -> dict[str, Any]:
        return {
            "snapshot_id": self.snapshot_id,
            "snapshot_digest": self.snapshot_digest,
            "skills": {k: v.to_dict() for k, v in sorted(self.skills.items())},
            "agents": {k: v.to_dict() for k, v in sorted(self.agents.items())},
            "workflows": {k: v.to_dict() for k, v in sorted(self.workflows.items())},
            "anti_skills": {k: v.to_dict() for k, v in sorted(self.anti_skills.items())},
            "authority_effect": self.authority_effect,
        }
