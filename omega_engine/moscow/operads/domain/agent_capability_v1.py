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


@dataclass(frozen=True, slots=True)
class AgentCapabilityV1:
    agent_id: str
    name: str
    description: str
    model: str
    source_path: str
    source_digest: str
    license_digest: str
    licensed_skill_ids: tuple[str, ...]
    licensed_colour_ids: tuple[str, ...]
    tools: tuple[str, ...]
    standalone: bool
    entrypoint_state: str = TRACKED_ENTRYPOINT_V1
    authority_effect: str = AUTHORITY_EFFECT_NONE

    def __post_init__(self) -> None:
        _text(self.agent_id, "agent.agent_id", identifier=True)
        _text(self.name, f"{self.agent_id}.name", identifier=True)
        if self.name != self.agent_id:
            _refuse("NAME_ID_REFUSED", self.agent_id, "agent name must equal agent_id")
        _text(self.description, f"{self.agent_id}.description")
        _text(self.model, f"{self.agent_id}.model")
        _path(self.source_path, f"{self.agent_id}.source_path")
        _digest(self.source_digest, f"{self.agent_id}.source_digest")
        _digest(self.license_digest, f"{self.agent_id}.license_digest")
        _strings(
            self.licensed_skill_ids,
            f"{self.agent_id}.licensed_skill_ids",
            identifiers=True,
            allow_empty=False,
        )
        colours = _strings(
            self.licensed_colour_ids, f"{self.agent_id}.licensed_colour_ids", allow_empty=False
        )
        if any((colour not in OPERAD_COLOURS_V1 for colour in colours)):
            _refuse("COLOUR_REFUSED", self.agent_id, "unknown licensed colour")
        _strings(self.tools, f"{self.agent_id}.tools")
        if type(self.standalone) is not bool:
            _refuse("BOOLEAN_REFUSED", self.agent_id, "standalone must be bool")
        if self.entrypoint_state != TRACKED_ENTRYPOINT_V1:
            _refuse(
                "ENTRYPOINT_STATE_REFUSED", self.agent_id, "agent must be Git-tracked canonical"
            )
        if self.authority_effect != AUTHORITY_EFFECT_NONE:
            _refuse("AUTHORITY_REFUSED", self.agent_id, "authority_effect must be none")
        expected_license_digest = compute_agent_license_digest(
            agent_id=self.agent_id,
            licensed_skill_ids=self.licensed_skill_ids,
            licensed_colour_ids=self.licensed_colour_ids,
            tools=self.tools,
            standalone=self.standalone,
        )
        if self.license_digest != expected_license_digest:
            _refuse(
                "LICENSE_DIGEST_MISMATCH_REFUSED", self.agent_id, "license digest does not verify"
            )

    def to_wire(self) -> dict[str, object]:
        return {
            "agent_id": self.agent_id,
            "authority_effect": self.authority_effect,
            "description": self.description,
            "entrypoint_state": self.entrypoint_state,
            "license_digest": self.license_digest,
            "licensed_colour_ids": list(self.licensed_colour_ids),
            "licensed_skill_ids": list(self.licensed_skill_ids),
            "model": self.model,
            "name": self.name,
            "source_digest": self.source_digest,
            "source_path": self.source_path,
            "standalone": self.standalone,
            "tools": list(self.tools),
        }
