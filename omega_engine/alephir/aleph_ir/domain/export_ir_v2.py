"""`export-ir-v2` record contract: what a consumer may read as authority (domain, pure).

AuthorityEffect: None.

Specification: `omega_engine/alephir/docs/EXPORT_IR_V2.md`.

A record's `kind` is authoritative only when `kind_status == "extracted"`.
`public-stub-unresolved` means the exporter read an `axiomInfo` from the
public shard of a module-system file without its private shard: the
declaration may be a theorem or definition whose body was not exported.  A
consumer that cannot use that distinction must not read such a record as an
axiom; `consumer_kind` maps it to `"unresolved"`.

An axiom census is authoritative only when its `transitive_status` is
`"collected"`; `transitive_axioms` raises otherwise.  v1 records (no
`schema_version` or `schema_version == 1`) carry no census.
"""
from __future__ import annotations

RECORD_SCHEMA = "export-ir-v2"
RECORD_SCHEMA_VERSION = 2
SUPPORTED_RECORD_VERSIONS = (0, 1, 2)
UNRESOLVED_KIND = "unresolved"

V2_REQUIRED_FIELDS = (
    "schema_version", "schema", "module", "source_file", "name", "kind",
    "kind_status", "is_private_name", "level_params", "type_tree", "body_tree", "body_status",
    "type_binders", "body_binders", "deps_type", "deps_body", "deps_value",
    "deps_value_status", "deps_rules", "deps_direct", "is_unsafe", "safety",
    "reducibility_hints", "mutual_group", "axiom_census", "attributes",
    "tree_stats", "extra",
)
KIND_STATUSES = ("extracted", "public-stub-unresolved")
BODY_STATUSES = ("extracted", "omitted-policy", "omitted-budget",
                 "not-applicable", "unavailable")
TRANSITIVE_STATUSES = ("collected", "incomplete-missing-constants",
                       "not-collected-scan-mode")


KINDS = ("def", "theorem", "axiom", "opaque", "inductive", "ctor", "recursor", "quot")
DEPS_VALUE_STATUSES = ("complete", "not-applicable", "unavailable")
SAFETIES = ("safe", "unsafe", "partial")
# field -> allowed JSON types ("null" allows None); shared with Rust
# (src/alephir/src/domain/export_record.rs) via
# tests/fixtures/export_ir_v2/schema_contract_cases.json.
V2_FIELD_TYPES = {
    "schema": ("str",), "module": ("str",), "source_file": ("str",),
    "name": ("str",), "kind": ("str",), "kind_status": ("str",),
    "body_status": ("str",), "deps_value_status": ("str",), "safety": ("str",),
    "is_private_name": ("bool",), "is_unsafe": ("bool",),
    "level_params": ("list",), "type_binders": ("list",), "body_binders": ("list",),
    "deps_type": ("list",), "deps_body": ("list",), "deps_value": ("list",),
    "deps_rules": ("list",), "deps_direct": ("list",), "type_tree": ("list",),
    "body_tree": ("list", "null"), "mutual_group": ("list", "null"),
    "reducibility_hints": ("dict", "null"), "axiom_census": ("dict",),
    "attributes": ("dict",), "tree_stats": ("dict",), "extra": ("dict",),
}
_PY_TYPES = {"str": str, "bool": bool, "list": list, "dict": dict}


class UnsupportedRecordAuthority(ValueError):
    """The record does not carry the authority the consumer asked for."""


# fields only an export-ir-v2 record carries; on a v0/v1 record they are refused
V2_ONLY_FIELDS = ("schema", "kind_status", "axiom_census", "attributes",
                  "deps_value_status", "is_private_name")


def _looks_v2(record: dict) -> bool:
    return any(f in record for f in V2_ONLY_FIELDS)


def record_version(record: dict) -> int:
    """`schema_version`; a record with no version is v1 only when it carries
    no v2 field.  A non-integer (including a boolean) is refused, never
    defaulted (F05)."""
    if "schema_version" not in record:
        if _looks_v2(record):
            raise UnsupportedRecordAuthority("export-ir-v2 shaped record has no schema_version")
        return 1
    version = record["schema_version"]
    if type(version) is not int:
        raise UnsupportedRecordAuthority(f"schema_version is not an integer: {version!r}")
    return version


def _type_ok(value, allowed) -> bool:
    if value is None:
        return "null" in allowed
    return any(type(value) is _PY_TYPES[t] for t in allowed if t != "null")


def _check_v2(record: dict) -> None:
    if "expr_encoding" in record or "expr_nodes" in record:
        # Phase 10.1B: shared node tables are read by the Rust engine only
        # (aleph-ir); the Python readers expect trees.  Typed refusal, never a
        # silent misread of a null tree.
        raise UnsupportedRecordAuthority(
            "unsupported-representation: shared-dag/v1 records are read by aleph-ir (Rust) only")
    missing = [f for f in V2_REQUIRED_FIELDS if f not in record]
    if missing:
        raise UnsupportedRecordAuthority(f"export-ir-v2 record missing {missing}")
    for f, allowed in V2_FIELD_TYPES.items():
        if not _type_ok(record[f], allowed):
            raise UnsupportedRecordAuthority(f"export-ir-v2 field {f} has wrong type")
    if record["schema"] != RECORD_SCHEMA:
        raise UnsupportedRecordAuthority(f"schema {record['schema']!r} is not {RECORD_SCHEMA}")
    for f, allowed in (("kind", KINDS), ("kind_status", KIND_STATUSES),
                       ("body_status", BODY_STATUSES),
                       ("deps_value_status", DEPS_VALUE_STATUSES), ("safety", SAFETIES)):
        if record[f] not in allowed:
            raise UnsupportedRecordAuthority(f"unknown {f} {record[f]!r}")
    if (record["body_tree"] is not None) != (record["body_status"] == "extracted"):
        raise UnsupportedRecordAuthority("body_tree present iff body_status is extracted")
    if record["kind_status"] == "public-stub-unresolved" and (
            record["kind"] != "axiom" or record["body_status"] != "unavailable"):
        raise UnsupportedRecordAuthority("public stub must be an axiomInfo with body unavailable")
    if record["is_unsafe"] != (record["safety"] == "unsafe"):
        raise UnsupportedRecordAuthority("is_unsafe disagrees with safety")
    census = record["axiom_census"]
    status = census.get("transitive_status")
    if status not in TRANSITIVE_STATUSES:
        raise UnsupportedRecordAuthority(f"unknown transitive_status {status!r}")
    axioms = census.get("transitive_axioms")
    if status == "collected":
        if type(axioms) is not list or not all(type(a) is str for a in axioms):
            raise UnsupportedRecordAuthority("collected census without a list of names")
    elif status == "not-collected-scan-mode" and axioms is not None:
        raise UnsupportedRecordAuthority("scan-mode census carries transitive_axioms")


def check_record_schema(record: dict) -> int:
    """Version of `record`; refuses versions this code does not know and v2
    records that break the shared contract (fields, types, enums,
    cross-field rules)."""
    if not isinstance(record, dict):
        raise UnsupportedRecordAuthority("export record is not an object")
    version = record_version(record)
    if version not in SUPPORTED_RECORD_VERSIONS:
        raise UnsupportedRecordAuthority(
            f"export record schema_version {version} is not supported "
            f"(supported: {SUPPORTED_RECORD_VERSIONS})")
    if version == 2:
        _check_v2(record)
    elif _looks_v2(record):
        # a v0/v1 label on a record carrying v2 identifiers or v2-only
        # authority fields is a contradiction, not a downgrade
        raise UnsupportedRecordAuthority(
            f"schema_version {version} contradicts v2 fields "
            f"{[f for f in V2_ONLY_FIELDS if f in record]}")
    return version


def kind_is_authoritative(record: dict) -> bool:
    if record_version(record) < 2:
        return True  # v1 never distinguished; its consumers already accept that
    return record.get("kind_status") == "extracted"


def consumer_kind(record: dict) -> str:
    """`kind` when authoritative, else `"unresolved"` (never `"axiom"`)."""
    kind = str(record.get("kind") or "def")
    return kind if kind_is_authoritative(record) else UNRESOLVED_KIND


def transitive_axioms(record: dict) -> list[str]:
    """Collected transitive axiom census; refuses anything less."""
    if record_version(record) < 2:
        raise UnsupportedRecordAuthority("v1 export record has no axiom census")
    census = record.get("axiom_census")
    if not isinstance(census, dict) or census.get("transitive_status") != "collected":
        status = census.get("transitive_status") if isinstance(census, dict) else None
        raise UnsupportedRecordAuthority(f"axiom census not collected ({status})")
    axioms = census.get("transitive_axioms")
    if not isinstance(axioms, list) or not all(isinstance(a, str) for a in axioms):
        raise UnsupportedRecordAuthority("malformed transitive_axioms")
    return list(axioms)


def attributes_queried(record: dict) -> bool:
    attrs = record.get("attributes")
    return isinstance(attrs, dict) and attrs.get("status") == "queried"


def has_rewriting_attributes(record: dict) -> bool | None:
    """True/False when attributes were queried; None when they were not
    (absent attribute and unqueried attribute are different)."""
    if not attributes_queried(record):
        return None
    attrs = record["attributes"]
    return bool(attrs.get("simp") or attrs.get("instance") or attrs.get("coe")
                or attrs.get("ext") or attrs.get("coe_decl")
                or attrs.get("reducibility") not in (None, "semireducible"))
