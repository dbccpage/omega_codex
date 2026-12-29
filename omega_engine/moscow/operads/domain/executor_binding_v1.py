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
class ExecutorBindingV1:
    """UNBOUND, or BOUND to host code the compiler found and digested.

    Source frontmatter can never declare a binding; only the compiler sets BOUND, from
    the op inventory, after checking every op of the skill has a registered host executor.
    BOUND says the code exists at these bytes, not that it is correct or authorized.
    """

    state: str = UNBOUND_EXECUTOR_V1
    host_executor_id: str | None = None
    implementation_digest: str | None = None

    def __post_init__(self) -> None:
        if self.state not in EXECUTOR_STATES_V1:
            _refuse("EXECUTOR_STATE_REFUSED", "executor.state", f"{self.state!r}")
        if self.state == UNBOUND_EXECUTOR_V1:
            if self.host_executor_id is not None or self.implementation_digest is not None:
                _refuse(
                    "EXECUTOR_BINDING_REFUSED",
                    "executor",
                    "unbound declarations cannot claim an executor",
                )
            return
        _text(self.host_executor_id, "executor.host_executor_id")
        _digest(self.implementation_digest, "executor.implementation_digest")

    def to_wire(self) -> dict[str, object]:
        return {
            "host_executor_id": self.host_executor_id,
            "implementation_digest": self.implementation_digest,
            "state": self.state,
        }
