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
class ResourceRefV1:
    path: str
    sha256: str
    byte_length: int

    def __post_init__(self) -> None:
        _path(self.path, "resource.path")
        _digest(self.sha256, "resource.sha256")
        if type(self.byte_length) is not int or self.byte_length < 0:
            _refuse("LENGTH_REFUSED", self.path, "byte_length must be a non-negative int")

    def to_wire(self) -> dict[str, object]:
        return {"byte_length": self.byte_length, "path": self.path, "sha256": self.sha256}
