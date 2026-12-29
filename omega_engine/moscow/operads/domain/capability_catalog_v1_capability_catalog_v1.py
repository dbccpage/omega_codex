from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass, replace
from typing import Any, NoReturn
from .operad.colours import ADMITTED_FINITE_COLOURS
from .capability_catalog_v1_support import (
    AGENT_LICENSE_DIGEST_DOMAIN_V1,
    AUTHORITY_EFFECT_NONE,
    BOUND_EXECUTOR_V1,
    CATALOG_DIGEST_DOMAIN_V1,
    CATALOG_SCHEMA_V1,
    EXECUTOR_STATES_V1,
    OPERAD_COLOURS_V1,
    TRACKED_ENTRYPOINT_V1,
    TRACKED_INVENTORY_V1,
    UNBOUND_EXECUTOR_V1,
    _ID_RE,
    _SHA256_RE,
    _agent_from_wire,
    _canonical_json,
    _digest,
    _duplicate_refusing_object,
    _exact_keys,
    _executor_from_wire,
    _path,
    _refuse,
    _resource_from_wire,
    _skill_from_wire,
    _strings,
    _text,
    _validate_dependency_dag,
    compute_agent_license_digest,
    compute_catalog_digest,
    decode_capability_catalog,
    encode_capability_catalog,
    seal_capability_catalog,
)
from .agent_capability_v1 import AgentCapabilityV1
from .skill_capability_v1 import SkillCapabilityV1


@dataclass(frozen=True, slots=True)
class CapabilityCatalogV1:
    skills: tuple[SkillCapabilityV1, ...]
    agents: tuple[AgentCapabilityV1, ...]
    catalog_digest: str
    schema_version: str = CATALOG_SCHEMA_V1
    inventory_kind: str = TRACKED_INVENTORY_V1
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        from .agent_capability_v1 import AgentCapabilityV1
        from .skill_capability_v1 import SkillCapabilityV1

        if self.schema_version != CATALOG_SCHEMA_V1:
            _refuse("SCHEMA_REFUSED", "catalog", "unsupported schema")
        if self.inventory_kind != TRACKED_INVENTORY_V1:
            _refuse("INVENTORY_KIND_REFUSED", "catalog", "inventory is not Git-tracked")
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            _refuse("AUTHORITY_REFUSED", "catalog", "authority_effect must be none")
        _digest(self.catalog_digest, "catalog.catalog_digest")
        if type(self.skills) is not tuple or type(self.agents) is not tuple:
            _refuse("CATALOG_LIST_REFUSED", "catalog", "skills and agents must be tuples")
        if any((type(item) is not SkillCapabilityV1 for item in self.skills)):
            _refuse(
                "SKILL_TYPE_REFUSED",
                "catalog.skills",
                "skills must contain exact SkillCapabilityV1 values",
            )
        if any((type(item) is not AgentCapabilityV1 for item in self.agents)):
            _refuse(
                "AGENT_TYPE_REFUSED",
                "catalog.agents",
                "agents must contain exact AgentCapabilityV1 values",
            )
        skill_ids = tuple((item.skill_id for item in self.skills))
        agent_ids = tuple((item.agent_id for item in self.agents))
        if skill_ids != tuple(sorted(set(skill_ids))) or not skill_ids:
            _refuse(
                "SKILL_ORDER_REFUSED",
                "catalog.skills",
                "skills must be non-empty, sorted, and unique",
            )
        if agent_ids != tuple(sorted(set(agent_ids))):
            _refuse("AGENT_ORDER_REFUSED", "catalog.agents", "agents must be sorted and unique")
        skills = {item.skill_id: item for item in self.skills}
        for skill in self.skills:
            missing = set(skill.declared_dependencies) - set(skills)
            if missing:
                _refuse(
                    "DEPENDENCY_REFUSED", skill.skill_id, f"unknown dependencies {sorted(missing)}"
                )
        _validate_dependency_dag(skills)
        for agent in self.agents:
            missing = set(agent.licensed_skill_ids) - set(skills)
            if missing:
                _refuse("LICENSE_REFUSED", agent.agent_id, f"unknown skills {sorted(missing)}")
            allowed = set(agent.licensed_colour_ids)
            for skill_id in agent.licensed_skill_ids:
                operation = skills[skill_id]
                used = set(operation.source_colours) | {operation.target_colour}
                if not used <= allowed:
                    _refuse(
                        "LICENSE_COLOUR_ESCAPE_REFUSED",
                        agent.agent_id,
                        f"{skill_id} uses {sorted(used - allowed)}",
                    )

    def to_wire(self, *, include_digest: bool = True) -> dict[str, object]:
        result: dict[str, object] = {
            "agents": [item.to_wire() for item in self.agents],
            "authority_effect": self.authority_effect,
            "inventory_kind": self.inventory_kind,
            "schema_version": self.schema_version,
            "skills": [item.to_wire() for item in self.skills],
        }
        if include_digest:
            result["catalog_digest"] = self.catalog_digest
        return result
