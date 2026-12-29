from __future__ import annotations

import hashlib
import json
import re
from dataclasses import dataclass, replace
from typing import Any, NoReturn
from .operad.colours import ADMITTED_FINITE_COLOURS

CATALOG_SCHEMA_V1 = "omega.oewas.capability_catalog.v1"
CATALOG_DIGEST_DOMAIN_V1 = b"omega.oewas.capability_catalog.v1\x00"
AGENT_LICENSE_DIGEST_DOMAIN_V1 = b"omega.oewas.agent_license.v1\x00"
AUTHORITY_EFFECT_NONE = "none"
TRACKED_INVENTORY_V1 = "GIT_TRACKED_CANONICAL_ENTRYPOINTS"
TRACKED_ENTRYPOINT_V1 = "TRACKED_CANONICAL"
UNBOUND_EXECUTOR_V1 = "UNBOUND"
BOUND_EXECUTOR_V1 = "BOUND"
EXECUTOR_STATES_V1 = frozenset({UNBOUND_EXECUTOR_V1, BOUND_EXECUTOR_V1})
OPERAD_COLOURS_V1 = frozenset(ADMITTED_FINITE_COLOURS)
_ID_RE = re.compile("[a-z0-9][a-z0-9_-]{0,127}")
_SHA256_RE = re.compile("[0-9a-f]{64}")


def _refuse(code: str, locus: str, detail: str) -> NoReturn:
    from .capability_catalog_refusal import CapabilityCatalogRefusal

    raise CapabilityCatalogRefusal(code, locus, detail)


def _text(value: object, locus: str, *, identifier: bool = False) -> str:
    if type(value) is not str or not value or len(value) > 16384:
        _refuse("TEXT_REFUSED", locus, "expected a bounded non-empty exact string")
    if identifier and _ID_RE.fullmatch(value) is None:
        _refuse("IDENTIFIER_REFUSED", locus, f"invalid identifier {value!r}")
    return value


def _digest(value: object, locus: str) -> str:
    if type(value) is not str or _SHA256_RE.fullmatch(value) is None:
        _refuse("DIGEST_REFUSED", locus, "expected a lowercase SHA-256 digest")
    return value


def _path(value: object, locus: str) -> str:
    path = _text(value, locus)
    parts = path.split("/")
    if (
        "\\" in path
        or ":" in path
        or path.startswith("/")
        or any((ord(character) < 32 or ord(character) == 127 for character in path))
        or any((part in {"", ".", ".."} for part in parts))
    ):
        _refuse("PATH_REFUSED", locus, f"non-canonical relative path {path!r}")
    return path


def _strings(
    value: object,
    locus: str,
    *,
    identifiers: bool = False,
    allow_empty: bool = True,
    sorted_unique: bool = True,
) -> tuple[str, ...]:
    if type(value) not in (tuple, list):
        _refuse("LIST_REFUSED", locus, "expected an exact list or tuple")
    result = tuple(
        (
            _text(item, f"{locus}[{index}]", identifier=identifiers)
            for index, item in enumerate(value)
        )
    )
    if not allow_empty and (not result):
        _refuse("EMPTY_LIST_REFUSED", locus, "at least one item is required")
    if sorted_unique and result != tuple(sorted(set(result))):
        _refuse("ORDER_REFUSED", locus, "items must be sorted and unique")
    return result


def _exact_keys(value: object, expected: set[str], locus: str) -> dict[str, Any]:
    if type(value) is not dict:
        _refuse("OBJECT_REFUSED", locus, "expected an exact object")
    actual = set(value)
    if actual != expected:
        _refuse(
            "FIELD_SET_REFUSED",
            locus,
            f"missing={sorted(expected - actual)} unknown={sorted(actual - expected)}",
        )
    return value


def compute_agent_license_digest(
    *,
    agent_id: str,
    licensed_skill_ids: tuple[str, ...],
    licensed_colour_ids: tuple[str, ...],
    tools: tuple[str, ...],
    standalone: bool,
) -> str:
    payload = {
        "agent_id": agent_id,
        "authority_effect": AUTHORITY_EFFECT_NONE,
        "licensed_colour_ids": list(licensed_colour_ids),
        "licensed_skill_ids": list(licensed_skill_ids),
        "standalone": standalone,
        "tools": list(tools),
    }
    return hashlib.sha256(AGENT_LICENSE_DIGEST_DOMAIN_V1 + _canonical_json(payload)).hexdigest()


def _validate_dependency_dag(skills: dict[str, SkillCapabilityV1]) -> None:
    states: dict[str, int] = {}

    def visit(skill_id: str, trail: tuple[str, ...]) -> None:
        state = states.get(skill_id, 0)
        if state == 2:
            return
        if state == 1:
            cycle = (*trail, skill_id)
            _refuse("DEPENDENCY_CYCLE_REFUSED", skill_id, " -> ".join(cycle))
        states[skill_id] = 1
        for dependency in skills[skill_id].declared_dependencies:
            visit(dependency, (*trail, skill_id))
        states[skill_id] = 2

    for skill_id in sorted(skills):
        visit(skill_id, ())


def _canonical_json(value: object) -> bytes:
    from .capability_catalog_refusal import CapabilityCatalogRefusal

    try:
        return (
            json.dumps(
                value, sort_keys=True, separators=(",", ":"), ensure_ascii=True, allow_nan=False
            )
            + "\n"
        ).encode("ascii")
    except (TypeError, ValueError, UnicodeError) as error:
        raise CapabilityCatalogRefusal("JSON_REFUSED", "catalog", str(error)) from error


def compute_catalog_digest(catalog: CapabilityCatalogV1) -> str:
    return hashlib.sha256(
        CATALOG_DIGEST_DOMAIN_V1 + _canonical_json(catalog.to_wire(include_digest=False))
    ).hexdigest()


def seal_capability_catalog(
    *, skills: tuple[SkillCapabilityV1, ...], agents: tuple[AgentCapabilityV1, ...]
) -> CapabilityCatalogV1:
    from .capability_catalog_v1_capability_catalog_v1 import CapabilityCatalogV1

    provisional = CapabilityCatalogV1(skills=skills, agents=agents, catalog_digest="0" * 64)
    return replace(provisional, catalog_digest=compute_catalog_digest(provisional))


def encode_capability_catalog(catalog: CapabilityCatalogV1) -> bytes:
    from .capability_catalog_v1_capability_catalog_v1 import CapabilityCatalogV1

    if type(catalog) is not CapabilityCatalogV1:
        _refuse("TYPE_REFUSED", "catalog", "expected CapabilityCatalogV1")
    if compute_catalog_digest(catalog) != catalog.catalog_digest:
        _refuse("DIGEST_MISMATCH_REFUSED", "catalog", "catalog digest does not verify")
    return _canonical_json(catalog.to_wire())


def _duplicate_refusing_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            _refuse("DUPLICATE_KEY_REFUSED", key, "duplicate JSON key")
        result[key] = value
    return result


def _resource_from_wire(value: object, locus: str) -> ResourceRefV1:
    from .resource_ref_v1 import ResourceRefV1

    row = _exact_keys(value, {"byte_length", "path", "sha256"}, locus)
    return ResourceRefV1(path=row["path"], sha256=row["sha256"], byte_length=row["byte_length"])


def _executor_from_wire(value: object, locus: str) -> ExecutorBindingV1:
    from .executor_binding_v1 import ExecutorBindingV1

    row = _exact_keys(value, {"host_executor_id", "implementation_digest", "state"}, locus)
    return ExecutorBindingV1(
        state=row["state"],
        host_executor_id=row["host_executor_id"],
        implementation_digest=row["implementation_digest"],
    )


def _skill_from_wire(value: object, locus: str) -> SkillCapabilityV1:
    from .skill_capability_v1 import SkillCapabilityV1

    keys = {
        "agent_scope",
        "arity",
        "authority_effect",
        "declared_dependencies",
        "declared_triggers",
        "description",
        "entrypoint_state",
        "equivariant",
        "executor",
        "families",
        "invocation",
        "invocation_explicit",
        "name",
        "package_resources",
        "residual_effect",
        "skill_id",
        "source_colours",
        "source_digest",
        "source_path",
        "target_colour",
    }
    row = _exact_keys(value, keys, locus)
    resources = row["package_resources"]
    if type(resources) is not list:
        _refuse("RESOURCE_LIST_REFUSED", locus, "package_resources must be a list")
    return SkillCapabilityV1(
        skill_id=row["skill_id"],
        name=row["name"],
        description=row["description"],
        source_path=row["source_path"],
        source_digest=row["source_digest"],
        source_colours=_strings(
            row["source_colours"], f"{locus}.source_colours", sorted_unique=False
        ),
        target_colour=row["target_colour"],
        arity=row["arity"],
        residual_effect=row["residual_effect"],
        invocation=row["invocation"],
        invocation_explicit=row["invocation_explicit"],
        families=_strings(
            row["families"], f"{locus}.families", identifiers=True, allow_empty=False
        ),
        declared_dependencies=_strings(
            row["declared_dependencies"], f"{locus}.declared_dependencies", identifiers=True
        ),
        declared_triggers=_strings(row["declared_triggers"], f"{locus}.declared_triggers"),
        package_resources=tuple(
            (
                _resource_from_wire(item, f"{locus}.package_resources[{index}]")
                for index, item in enumerate(resources)
            )
        ),
        executor=_executor_from_wire(row["executor"], f"{locus}.executor"),
        equivariant=row["equivariant"],
        agent_scope=_strings(row["agent_scope"], f"{locus}.agent_scope"),
        entrypoint_state=row["entrypoint_state"],
        authority_effect=row["authority_effect"],
    )


def _agent_from_wire(value: object, locus: str) -> AgentCapabilityV1:
    from .agent_capability_v1 import AgentCapabilityV1

    keys = {
        "agent_id",
        "authority_effect",
        "description",
        "entrypoint_state",
        "license_digest",
        "licensed_colour_ids",
        "licensed_skill_ids",
        "model",
        "name",
        "source_digest",
        "source_path",
        "standalone",
        "tools",
    }
    row = _exact_keys(value, keys, locus)
    return AgentCapabilityV1(
        agent_id=row["agent_id"],
        name=row["name"],
        description=row["description"],
        model=row["model"],
        source_path=row["source_path"],
        source_digest=row["source_digest"],
        license_digest=row["license_digest"],
        licensed_skill_ids=_strings(
            row["licensed_skill_ids"],
            f"{locus}.licensed_skill_ids",
            identifiers=True,
            allow_empty=False,
        ),
        licensed_colour_ids=_strings(
            row["licensed_colour_ids"], f"{locus}.licensed_colour_ids", allow_empty=False
        ),
        tools=_strings(row["tools"], f"{locus}.tools"),
        standalone=row["standalone"],
        entrypoint_state=row["entrypoint_state"],
        authority_effect=row["authority_effect"],
    )


def decode_capability_catalog(data: bytes) -> CapabilityCatalogV1:
    from .capability_catalog_refusal import CapabilityCatalogRefusal
    from .capability_catalog_v1_capability_catalog_v1 import CapabilityCatalogV1

    if type(data) is not bytes or not data or b"\r" in data or data.startswith(b"\xef\xbb\xbf"):
        _refuse("BYTES_REFUSED", "catalog", "catalog must be non-empty LF UTF-8 without BOM")
    try:
        wire = json.loads(
            data.decode("utf-8", errors="strict"),
            object_pairs_hook=_duplicate_refusing_object,
            parse_float=lambda _value: _refuse("FLOAT_REFUSED", "catalog", "floats are forbidden"),
            parse_constant=lambda _value: _refuse(
                "CONSTANT_REFUSED", "catalog", "non-finite values are forbidden"
            ),
        )
    except CapabilityCatalogRefusal:
        raise
    except (UnicodeError, json.JSONDecodeError) as error:
        raise CapabilityCatalogRefusal("JSON_REFUSED", "catalog", str(error)) from error
    row = _exact_keys(
        wire,
        {
            "agents",
            "authority_effect",
            "catalog_digest",
            "inventory_kind",
            "schema_version",
            "skills",
        },
        "catalog",
    )
    if type(row["skills"]) is not list or type(row["agents"]) is not list:
        _refuse("CATALOG_LIST_REFUSED", "catalog", "skills and agents must be lists")
    catalog = CapabilityCatalogV1(
        skills=tuple(
            (
                _skill_from_wire(item, f"catalog.skills[{index}]")
                for index, item in enumerate(row["skills"])
            )
        ),
        agents=tuple(
            (
                _agent_from_wire(item, f"catalog.agents[{index}]")
                for index, item in enumerate(row["agents"])
            )
        ),
        catalog_digest=row["catalog_digest"],
        schema_version=row["schema_version"],
        inventory_kind=row["inventory_kind"],
        authority_effect=row["authority_effect"],
    )
    if data != encode_capability_catalog(catalog):
        _refuse("NONCANONICAL_JSON_REFUSED", "catalog", "catalog bytes are not canonical")
    return catalog


_EXPORTS = [
    "BOUND_EXECUTOR_V1",
    "OPERAD_COLOURS_V1",
    "AgentCapabilityV1",
    "CapabilityCatalogRefusal",
    "CapabilityCatalogV1",
    "ExecutorBindingV1",
    "ResourceRefV1",
    "SkillCapabilityV1",
    "compute_agent_license_digest",
    "compute_catalog_digest",
    "decode_capability_catalog",
    "encode_capability_catalog",
    "seal_capability_catalog",
]

from typing import TYPE_CHECKING

if TYPE_CHECKING:
    from .agent_capability_v1 import AgentCapabilityV1
    from .capability_catalog_v1_capability_catalog_v1 import CapabilityCatalogV1
    from .executor_binding_v1 import ExecutorBindingV1
    from .resource_ref_v1 import ResourceRefV1
    from .skill_capability_v1 import SkillCapabilityV1
