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


class UnsupportedRecordAuthority(ValueError):
    """The record does not carry the authority the consumer asked for."""


def record_version(record: dict) -> int:
    version = record.get("schema_version", 1)
    if type(version) is not int:
        raise UnsupportedRecordAuthority(f"schema_version is not an integer: {version!r}")
    return version


def check_record_schema(record: dict) -> int:
    """Version of `record`; refuses versions this code does not know and v2
    records missing required fields."""
    version = record_version(record)
    if version not in SUPPORTED_RECORD_VERSIONS:
        raise UnsupportedRecordAuthority(
            f"export record schema_version {version} is not supported "
            f"(supported: {SUPPORTED_RECORD_VERSIONS})")
    if version == 2:
        missing = [f for f in V2_REQUIRED_FIELDS if f not in record]
        if missing:
            raise UnsupportedRecordAuthority(f"export-ir-v2 record missing {missing}")
        if record["kind_status"] not in KIND_STATUSES:
            raise UnsupportedRecordAuthority(f"unknown kind_status {record['kind_status']!r}")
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
