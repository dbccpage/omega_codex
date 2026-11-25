"""Opaque-box JSON Schema (Draft 2020-12) and structural contract validators."""

from __future__ import annotations

from pathlib import Path
import re
from typing import Any

from jsonschema import Draft202012Validator

from .contracts import (
    BLOB_HEAD_EXCERPT_BYTES,
    BLOB_TRUNCATION_THRESHOLD_BYTES,
    BUCKETS,
    CORE_ALLOWED_LEAN_AXIOMS,
    DAG_V2_SCHEMA_VERSION,
    DEDUCTIVE_EDGE_KINDS,
    EDGE_DOC_APPROVAL_STATUSES,
    EDGE_GATE_STATUSES,
    EDGE_KINDS,
    EXTERNAL_URI_SCHEMES,
    FORBIDDEN_CORE_LEAN_AXIOMS,
    GATE_RECEIPT_SCHEMA_VERSION,
    GATE_RECEIPT_STATUSES,
    GATE_TARGET_KINDS,
    LOCATOR_KINDS,
    NODE_GATE_STATUSES,
    REQUIRED_GATE_CHECKS,
    ContractViolation,
    ValidationResult,
    compute_sha256_bytes,
    compute_sha256_text,
    is_sha256_hex,
    is_strict_int,
    is_utc_iso_timestamp,
)

_GIT_SHA_RE = re.compile(r"^(?:[0-9a-f]{40}|[0-9a-f]{64})$")

_LOCATOR_REQUIRED_BY_KIND: dict[str, tuple[str, ...]] = {
    "local_disk": ("kind", "role", "path"),
    "git_blob": ("kind", "role", "repo", "commit_sha", "path"),
    "lean_decl": ("kind", "role", "module", "file", "theorems"),
    "rust_check": ("kind", "role", "crate", "target"),
    "vector_store": ("kind", "role", "provider", "store_id", "file_id"),
    "postgres_pgvector": ("kind", "role", "dsn_alias", "schema", "table", "primary_key"),
    "graph_db": ("kind", "role", "engine", "node_uri"),
    "object_storage": ("kind", "role", "provider", "bucket", "storage_key", "content_sha256"),
    "external_uri": ("kind", "role", "scheme", "uri", "identifier"),
}

_LOCATOR_OPTIONAL_STR_BY_KIND: dict[str, tuple[str, ...]] = {
    "local_disk": ("content_sha256", "symbol", "note"),
    "git_blob": ("git_blob_sha", "symbol"),
    "lean_decl": ("receipt_path", "source_sha256"),
    "rust_check": ("test_name", "file", "receipt_path", "bound_sha256"),
    "vector_store": ("chunk_id", "embedding_text_sha256"),
    "postgres_pgvector": (),
    "graph_db": ("query",),
    "object_storage": (),
    "external_uri": ("cached_cas_sha256", "triage_disposition"),
}


def _is_git_sha_hex(value: Any) -> bool:
    return isinstance(value, str) and bool(_GIT_SHA_RE.match(value))


def _non_blank_str_schema() -> dict[str, str]:
    return {"type": "string", "minLength": 1, "pattern": r"\S"}

DAG_NODE_V2_JSON_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "type": "object",
    "required": [
        "schema_version",
        "id",
        "code",
        "title",
        "statement",
        "statement_sha256",
        "bucket",
        "status_detail",
        "layer",
        "holds_on",
        "defines_terms",
        "subjects",
        "outgoing_edge_ids",
        "incoming_edge_ids",
        "artifacts",
        "revision",
        "gate_status",
    ],
    "properties": {
        "schema_version": {"const": DAG_V2_SCHEMA_VERSION},
        "id": _non_blank_str_schema(),
        "code": _non_blank_str_schema(),
        "title": _non_blank_str_schema(),
        "statement": _non_blank_str_schema(),
        "statement_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "bucket": {"type": "string", "enum": sorted(BUCKETS)},
        "status_detail": _non_blank_str_schema(),
        "layer": _non_blank_str_schema(),
        "holds_on": {"type": "array", "items": _non_blank_str_schema()},
        "defines_terms": {"type": "array", "items": _non_blank_str_schema()},
        "subjects": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["system", "code"],
                "properties": {
                    "system": _non_blank_str_schema(),
                    "code": _non_blank_str_schema(),
                    "label": {"type": "string"},
                },
            },
        },
        "outgoing_edge_ids": {"type": "array", "items": _non_blank_str_schema()},
        "incoming_edge_ids": {"type": "array", "items": _non_blank_str_schema()},
        "artifacts": {"type": "array", "items": {"type": "object"}},
        "revision": {"type": "integer", "minimum": 1},
        "gate_status": {"type": "string", "enum": sorted(NODE_GATE_STATUSES)},
    },
}

EDGE_TERMS_DOC_JSON_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "type": "object",
    "required": [
        "doc_id",
        "title",
        "rule_ids",
        "terms_applied",
        "rationale",
        "countermodels_and_excluded_scope",
        "witness_locators",
        "approval_status",
        "doc_sha256",
    ],
    "properties": {
        "doc_id": _non_blank_str_schema(),
        "title": _non_blank_str_schema(),
        "rule_ids": {"type": "array", "items": _non_blank_str_schema()},
        "terms_applied": {"type": "array", "items": _non_blank_str_schema()},
        "rationale": _non_blank_str_schema(),
        "countermodels_and_excluded_scope": {"type": "array", "items": {"type": "string"}},
        "witness_locators": {"type": "array", "items": {"type": "object"}},
        "approval_status": {"type": "string", "enum": sorted(EDGE_DOC_APPROVAL_STATUSES)},
        "doc_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "reviewer_ref": _non_blank_str_schema(),
    },
}

EDGE_TRANSITION_V2_JSON_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "type": "object",
    "required": [
        "edge_id",
        "from_id",
        "to_id",
        "kind",
        "is_deductive",
        "terms_applied",
        "edge_terms_docs",
        "gate_status",
        "note",
    ],
    "properties": {
        "edge_id": _non_blank_str_schema(),
        "from_id": _non_blank_str_schema(),
        "to_id": _non_blank_str_schema(),
        "kind": {"type": "string", "enum": sorted(EDGE_KINDS)},
        "is_deductive": {"type": "boolean"},
        "terms_applied": {"type": "array", "items": _non_blank_str_schema()},
        "edge_terms_docs": {"type": "array", "items": {"type": "object"}},
        "gate_status": {"type": "string", "enum": sorted(EDGE_GATE_STATUSES)},
        "gate_receipt_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "note": _non_blank_str_schema(),
    },
}

GATE_RECEIPT_JSON_SCHEMA: dict[str, Any] = {
    "$schema": "https://json-schema.org/draft/2020-12/schema",
    "type": "object",
    "required": [
        "schema_version",
        "target_id",
        "target_kind",
        "status",
        "checks",
        "receipt_sha256",
        "evaluated_at_utc",
    ],
    "properties": {
        "schema_version": {"const": GATE_RECEIPT_SCHEMA_VERSION},
        "target_id": _non_blank_str_schema(),
        "target_kind": {"type": "string", "enum": sorted(GATE_TARGET_KINDS)},
        "status": {"type": "string", "enum": sorted(GATE_RECEIPT_STATUSES)},
        "checks": {
            "type": "array",
            "items": {
                "type": "object",
                "required": ["status"],
                "anyOf": [
                    {"required": ["name"]},
                    {"required": ["id"]},
                ],
                "properties": {
                    "id": _non_blank_str_schema(),
                    "name": _non_blank_str_schema(),
                    "passed": {"type": "boolean"},
                    "status": {"type": "string", "enum": ["PASS", "FAIL", "SKIP", "BLOCKED", "QUARANTINED"]},
                    "detail": {"type": "string"},
                    "failures": {"type": "array", "items": {"type": "string"}},
                    "warnings": {"type": "array", "items": {"type": "string"}},
                },
            },
        },
        "receipt_sha256": {"type": "string", "pattern": "^[0-9a-f]{64}$"},
        "evaluated_at_utc": _non_blank_str_schema(),
    },
}

_NODE_VALIDATOR = Draft202012Validator(DAG_NODE_V2_JSON_SCHEMA)
_DOC_VALIDATOR = Draft202012Validator(EDGE_TERMS_DOC_JSON_SCHEMA)
_EDGE_VALIDATOR = Draft202012Validator(EDGE_TRANSITION_V2_JSON_SCHEMA)
_RECEIPT_VALIDATOR = Draft202012Validator(GATE_RECEIPT_JSON_SCHEMA)


def _schema_errors(
    validator: Draft202012Validator,
    payload: Any,
    prefix: str,
) -> list[ContractViolation]:
    out: list[ContractViolation] = []
    for err in sorted(validator.iter_errors(payload), key=lambda e: list(e.path)):
        path = prefix + ("".join(f"[{p!r}]" for p in err.path))
        out.append(ContractViolation(code="SCHEMA_INVALID", path=path, message=err.message))
    return out


def _check_file_hash(
    file_path: Path,
    expected_sha: str | None,
    loc_path: str,
    violations: list[ContractViolation],
) -> None:
    if not file_path.exists():
        violations.append(
            ContractViolation(
                code="LOCATOR_MISSING_FILE",
                path=loc_path,
                message=f"referenced file does not exist: {file_path}",
            )
        )
        return
    if expected_sha is not None:
        if not is_sha256_hex(expected_sha):
            violations.append(
                ContractViolation(
                    code="INVALID_SHA256",
                    path=loc_path,
                    message=f"malformed expected sha256: {expected_sha!r}",
                )
            )
            return
        actual = compute_sha256_bytes(file_path.read_bytes())
        if actual != expected_sha:
            violations.append(
                ContractViolation(
                    code="LOCATOR_HASH_MISMATCH",
                    path=loc_path,
                    message=f"sha256 mismatch on {file_path}: expected {expected_sha}, got {actual}",
                )
            )


def validate_locator(
    locator: dict[str, Any],
    *,
    path_prefix: str = "locator",
    base_dir: Path | None = None,
    verify_files: bool = False,
    core_lean_only: bool = True,
) -> ValidationResult:
    """Validate one federated ArtifactLocator across all 9 union kinds."""
    violations: list[ContractViolation] = []
    if not isinstance(locator, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", path_prefix, "locator must be an object")]
        )

    kind = locator.get("kind")
    if not isinstance(kind, str) or kind not in LOCATOR_KINDS:
        violations.append(
            ContractViolation(
                code="UNKNOWN_LOCATOR_KIND",
                path=f"{path_prefix}.kind",
                message=f"unknown ArtifactLocator kind: {kind!r}",
            )
        )
        return ValidationResult.from_violations(violations)

    for req_field in _LOCATOR_REQUIRED_BY_KIND[kind]:
        val = locator.get(req_field)
        if req_field == "theorems":
            if val is None:
                violations.append(
                    ContractViolation(
                        code="MISSING_LOCATOR_FIELD",
                        path=f"{path_prefix}.{req_field}",
                        message=f"locator kind {kind!r} requires non-empty {req_field!r}",
                    )
                )
        elif not isinstance(val, str) or not val.strip():
            violations.append(
                ContractViolation(
                    code="MISSING_LOCATOR_FIELD",
                    path=f"{path_prefix}.{req_field}",
                    message=f"locator kind {kind!r} requires non-empty {req_field!r}",
                )
            )

    for opt_str_field in _LOCATOR_OPTIONAL_STR_BY_KIND[kind]:
        if opt_str_field in locator and locator[opt_str_field] is not None:
            opt_val = locator[opt_str_field]
            if not isinstance(opt_val, str) or not opt_val.strip():
                violations.append(
                    ContractViolation(
                        code="INVALID_LOCATOR_FIELD",
                        path=f"{path_prefix}.{opt_str_field}",
                        message=f"{opt_str_field} must be a non-empty non-whitespace string",
                    )
                )

    for opt_int_field in ("line_start", "line_end", "byte_size", "snapshot_revision"):
        if opt_int_field in locator and locator[opt_int_field] is not None:
            if not is_strict_int(locator[opt_int_field]) or locator[opt_int_field] < 0:
                violations.append(
                    ContractViolation(
                        code="INVALID_STRICT_INT",
                        path=f"{path_prefix}.{opt_int_field}",
                        message=f"{opt_int_field} must be a non-negative non-bool int",
                    )
                )

    if kind in {"local_disk", "git_blob"}:
        line_start = locator.get("line_start")
        line_end = locator.get("line_end")
        if line_start is not None and is_strict_int(line_start) and line_start < 1:
            violations.append(
                ContractViolation(
                    code="INVALID_LINE_SPAN",
                    path=f"{path_prefix}.line_start",
                    message=f"line_start must be >= 1, got {line_start}",
                )
            )
        if line_end is not None and is_strict_int(line_end) and line_end < 1:
            violations.append(
                ContractViolation(
                    code="INVALID_LINE_SPAN",
                    path=f"{path_prefix}.line_end",
                    message=f"line_end must be >= 1, got {line_end}",
                )
            )
        if (
            line_start is not None
            and line_end is not None
            and is_strict_int(line_start)
            and is_strict_int(line_end)
            and line_end < line_start
        ):
            violations.append(
                ContractViolation(
                    code="INVALID_LINE_SPAN",
                    path=f"{path_prefix}.line_end",
                    message=f"line_end ({line_end}) must be >= line_start ({line_start})",
                )
            )

    if kind == "local_disk":
        if "content_sha256" in locator and locator["content_sha256"] is not None:
            if not is_sha256_hex(locator["content_sha256"]):
                violations.append(
                    ContractViolation("INVALID_SHA256", f"{path_prefix}.content_sha256", "invalid 64-hex sha256")
                )
        if verify_files and base_dir is not None and isinstance(locator.get("path"), str):
            _check_file_hash(base_dir / locator["path"], locator.get("content_sha256"), path_prefix, violations)

    elif kind == "git_blob":
        commit_sha = locator.get("commit_sha")
        if commit_sha is not None and not _is_git_sha_hex(commit_sha):
            violations.append(
                ContractViolation(
                    code="INVALID_GIT_SHA",
                    path=f"{path_prefix}.commit_sha",
                    message="git_blob commit_sha must be 40 or 64 lowercase hex chars",
                )
            )
        git_blob_sha = locator.get("git_blob_sha")
        if git_blob_sha is not None and not _is_git_sha_hex(git_blob_sha):
            violations.append(
                ContractViolation(
                    code="INVALID_GIT_SHA",
                    path=f"{path_prefix}.git_blob_sha",
                    message="git_blob_sha must be 40 or 64 lowercase hex chars",
                )
            )

    elif kind == "lean_decl":
        theorems = locator.get("theorems")
        if (
            not isinstance(theorems, list)
            or len(theorems) == 0
            or not all(isinstance(t, str) and bool(t.strip()) for t in theorems)
        ):
            violations.append(
                ContractViolation(
                    code="INVALID_LEAN_THEOREMS",
                    path=f"{path_prefix}.theorems",
                    message="lean_decl requires non-empty list of non-blank theorem names",
                )
            )
        allowed = locator.get("allowed_axioms")
        if allowed is not None:
            if not isinstance(allowed, list) or not all(isinstance(a, str) and bool(a.strip()) for a in allowed):
                violations.append(
                    ContractViolation("INVALID_LEAN_AXIOMS", f"{path_prefix}.allowed_axioms", "must be list[str] of non-empty strings")
                )
            elif core_lean_only:
                bad = set(allowed) - CORE_ALLOWED_LEAN_AXIOMS
                if bad:
                    violations.append(
                        ContractViolation(
                            code="FORBIDDEN_LEAN_AXIOM",
                            path=f"{path_prefix}.allowed_axioms",
                            message=f"disallowed core Lean axioms: {sorted(bad)}",
                        )
                    )
        source_sha = locator.get("source_sha256")
        if source_sha is not None and not is_sha256_hex(source_sha):
            violations.append(
                ContractViolation("INVALID_SHA256", f"{path_prefix}.source_sha256", "invalid 64-hex sha256")
            )
        if verify_files and base_dir is not None and isinstance(locator.get("file"), str):
            _check_file_hash(base_dir / locator["file"], source_sha, path_prefix, violations)

    elif kind == "rust_check":
        if "bound_sha256" in locator and locator["bound_sha256"] is not None:
            if not is_sha256_hex(locator["bound_sha256"]):
                violations.append(
                    ContractViolation("INVALID_SHA256", f"{path_prefix}.bound_sha256", "invalid 64-hex sha256")
                )
        if verify_files and base_dir is not None and isinstance(locator.get("file"), str):
            _check_file_hash(base_dir / locator["file"], locator.get("bound_sha256"), path_prefix, violations)

    elif kind == "vector_store":
        emb_sha = locator.get("embedding_text_sha256")
        if emb_sha is not None and not is_sha256_hex(emb_sha):
            violations.append(
                ContractViolation("INVALID_SHA256", f"{path_prefix}.embedding_text_sha256", "invalid 64-hex sha256")
            )

    elif kind == "object_storage":
        if not is_sha256_hex(locator.get("content_sha256")):
            violations.append(
                ContractViolation(
                    code="INVALID_SHA256",
                    path=f"{path_prefix}.content_sha256",
                    message="object_storage requires valid 64-hex content_sha256",
                )
            )
        if verify_files and base_dir is not None and isinstance(locator.get("storage_key"), str):
            target_file = base_dir / locator["storage_key"]
            _check_file_hash(target_file, locator.get("content_sha256"), path_prefix, violations)
            byte_size = locator.get("byte_size")
            if target_file.is_file() and byte_size is not None and is_strict_int(byte_size):
                actual_size = len(target_file.read_bytes())
                if byte_size != actual_size:
                    violations.append(
                        ContractViolation(
                            code="BLOB_SIZE_MISMATCH",
                            path=f"{path_prefix}.byte_size",
                            message=f"byte_size mismatch on {target_file}: expected {byte_size}, got {actual_size}",
                        )
                    )

    elif kind == "external_uri":
        scheme = locator.get("scheme")
        if scheme not in EXTERNAL_URI_SCHEMES:
            violations.append(
                ContractViolation(
                    code="INVALID_EXTERNAL_SCHEME",
                    path=f"{path_prefix}.scheme",
                    message=f"external_uri scheme must be one of {sorted(EXTERNAL_URI_SCHEMES)}, got {scheme!r}",
                )
            )
        cas_sha = locator.get("cached_cas_sha256")
        if cas_sha is not None and not is_sha256_hex(cas_sha):
            violations.append(
                ContractViolation("INVALID_SHA256", f"{path_prefix}.cached_cas_sha256", "invalid 64-hex sha256")
            )

    return ValidationResult.from_violations(violations)


def validate_dag_node_v2(
    node: dict[str, Any],
    *,
    path_prefix: str = "node",
    check_statement_hash: bool = True,
    base_dir: Path | None = None,
    verify_files: bool = False,
) -> ValidationResult:
    """Validate a single DagNodeV2 payload against schema, E5, and E9."""
    violations = _schema_errors(_NODE_VALIDATOR, node, path_prefix)
    if not isinstance(node, dict):
        return ValidationResult.from_violations(violations)

    if not is_strict_int(node.get("revision")) or node.get("revision", 0) < 1:
        violations.append(
            ContractViolation(
                code="INVALID_STRICT_INT",
                path=f"{path_prefix}.revision",
                message="revision must be a strict non-bool int >= 1",
            )
        )

    if check_statement_hash and isinstance(node.get("statement"), str):
        expected_sha = compute_sha256_text(node["statement"])
        if node.get("statement_sha256") != expected_sha:
            violations.append(
                ContractViolation(
                    code="STALE_STATEMENT_SHA256",
                    path=f"{path_prefix}.statement_sha256",
                    message=f"statement_sha256 mismatch (E9): expected {expected_sha}, got {node.get('statement_sha256')!r}",
                )
            )

    if node.get("bucket") == "DERIVED":
        gate_status = node.get("gate_status")
        if gate_status == "NEEDS_RE_REVIEW":
            violations.append(
                ContractViolation(
                    code="UNREVIEWED_DERIVED_NODE",
                    path=f"{path_prefix}.gate_status",
                    message="DERIVED node cannot remain approved while gate_status is NEEDS_RE_REVIEW",
                )
            )
        elif gate_status in {"BLOCKED", "OWED", "QUARANTINED_UNVERIFIED"}:
            violations.append(
                ContractViolation(
                    code="INVALID_DERIVED_GATE_STATUS",
                    path=f"{path_prefix}.gate_status",
                    message=(
                        f"DERIVED node cannot have gate_status={gate_status!r}; "
                        "only APPROVED or LEGACY_UNATTESTED are valid"
                    ),
                )
            )
    elif node.get("bucket") == "IMAGINED" and node.get("gate_status") == "APPROVED":
        violations.append(
            ContractViolation(
                code="INVALID_IMAGINED_GATE_STATUS",
                path=f"{path_prefix}.gate_status",
                message="IMAGINED node cannot have gate_status='APPROVED'",
            )
        )

    for edge_list_field in ("outgoing_edge_ids", "incoming_edge_ids"):
        edge_ids = node.get(edge_list_field)
        if isinstance(edge_ids, list):
            seen_eids: set[str] = set()
            for eid in edge_ids:
                if isinstance(eid, str):
                    if eid in seen_eids:
                        violations.append(
                            ContractViolation(
                                code="DUPLICATE_EDGE_ID",
                                path=f"{path_prefix}.{edge_list_field}",
                                message=f"duplicate edge_id {eid!r} in {edge_list_field}",
                            )
                        )
                    seen_eids.add(eid)

    artifacts = node.get("artifacts")
    if isinstance(artifacts, list):
        for idx, loc in enumerate(artifacts):
            res = validate_locator(
                loc,
                path_prefix=f"{path_prefix}.artifacts[{idx}]",
                base_dir=base_dir,
                verify_files=verify_files,
            )
            violations.extend(res.violations)

    return ValidationResult.from_violations(violations)


def validate_edge_terms_doc(
    doc: dict[str, Any],
    *,
    path_prefix: str = "edge_terms_doc",
    base_dir: Path | None = None,
    verify_files: bool = False,
) -> ValidationResult:
    """Validate a single EdgeTermsDoc object."""
    violations = _schema_errors(_DOC_VALIDATOR, doc, path_prefix)
    if not isinstance(doc, dict):
        return ValidationResult.from_violations(violations)

    if doc.get("approval_status") == "APPROVED":
        if not doc.get("rule_ids"):
            violations.append(
                ContractViolation("EMPTY_RULE_IDS", f"{path_prefix}.rule_ids", "APPROVED doc requires rule_ids")
            )
        if not doc.get("terms_applied"):
            violations.append(
                ContractViolation("EMPTY_TERMS_APPLIED", f"{path_prefix}.terms_applied", "APPROVED doc requires terms_applied")
            )
        if not doc.get("witness_locators"):
            violations.append(
                ContractViolation(
                    code="EMPTY_WITNESS_LOCATORS",
                    path=f"{path_prefix}.witness_locators",
                    message="APPROVED EdgeTermsDoc requires non-empty witness_locators",
                )
            )

    for idx, loc in enumerate(doc.get("witness_locators") or []):
        res = validate_locator(
            loc,
            path_prefix=f"{path_prefix}.witness_locators[{idx}]",
            base_dir=base_dir,
            verify_files=verify_files,
        )
        violations.extend(res.violations)

    return ValidationResult.from_violations(violations)


def validate_edge_transition_v2(
    edge: dict[str, Any],
    *,
    path_prefix: str = "edge",
    base_dir: Path | None = None,
    verify_files: bool = False,
) -> ValidationResult:
    """Validate one EdgeTransitionV2 record including E4 is_deductive rules."""
    violations = _schema_errors(_EDGE_VALIDATOR, edge, path_prefix)
    if not isinstance(edge, dict):
        return ValidationResult.from_violations(violations)

    kind = edge.get("kind")
    is_deductive = edge.get("is_deductive")
    if isinstance(kind, str) and kind in EDGE_KINDS and isinstance(is_deductive, bool):
        expected_deductive = kind != "motivates_bridge"
        if is_deductive != expected_deductive:
            violations.append(
                ContractViolation(
                    code="NON_DEDUCTIVE_CONFLATION",
                    path=f"{path_prefix}.is_deductive",
                    message=f"kind={kind!r} requires is_deductive={expected_deductive}, got {is_deductive}",
                )
            )

    for idx, doc in enumerate(edge.get("edge_terms_docs") or []):
        res = validate_edge_terms_doc(
            doc,
            path_prefix=f"{path_prefix}.edge_terms_docs[{idx}]",
            base_dir=base_dir,
            verify_files=verify_files,
        )
        violations.extend(res.violations)

    if is_deductive is True and edge.get("gate_status") == "APPROVED":
        docs = edge.get("edge_terms_docs")
        if isinstance(docs, list):
            if len(docs) == 0:
                violations.append(
                    ContractViolation(
                        code="EMPTY_EDGE_TERMS_DOCS",
                        path=f"{path_prefix}.edge_terms_docs",
                        message="APPROVED deductive edge requires >=1 EdgeTermsDoc",
                    )
                )
            else:
                for didx, doc in enumerate(docs):
                    if isinstance(doc, dict) and doc.get("approval_status") != "APPROVED":
                        violations.append(
                            ContractViolation(
                                code="UNAPPROVED_EDGE_TERMS_DOC",
                                path=f"{path_prefix}.edge_terms_docs[{didx}].approval_status",
                                message=(
                                    f"doc {doc.get('doc_id')!r} has status "
                                    f"{doc.get('approval_status')!r}, expected APPROVED"
                                ),
                            )
                        )

    return ValidationResult.from_violations(violations)


def validate_graph_invariants(
    graph: dict[str, Any],
    *,
    base_dir: Path | None = None,
    verify_files: bool = False,
) -> ValidationResult:
    """Validate full DAG v2 graph invariants: E1, E2, E3, E4, E5, E9."""
    violations: list[ContractViolation] = []
    if not isinstance(graph, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "graph", "graph must be an object")]
        )

    nodes_raw = graph.get("nodes")
    edges_raw = graph.get("edges")
    if not isinstance(nodes_raw, list) or not isinstance(edges_raw, list):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "graph", "graph must contain list 'nodes' and list 'edges'")]
        )

    node_map: dict[str, dict[str, Any]] = {}
    for idx, node in enumerate(nodes_raw):
        res = validate_dag_node_v2(
            node,
            path_prefix=f"nodes[{idx}]",
            check_statement_hash=True,
            base_dir=base_dir,
            verify_files=verify_files,
        )
        violations.extend(res.violations)
        if isinstance(node, dict) and isinstance(node.get("id"), str):
            nid = node["id"]
            if nid in node_map:
                violations.append(
                    ContractViolation("DUPLICATE_NODE_ID", f"nodes[{idx}].id", f"duplicate node id {nid!r}")
                )
            node_map[nid] = node

    edge_map: dict[str, dict[str, Any]] = {}
    for idx, edge in enumerate(edges_raw):
        res = validate_edge_transition_v2(
            edge,
            path_prefix=f"edges[{idx}]",
            base_dir=base_dir,
            verify_files=verify_files,
        )
        violations.extend(res.violations)
        if not isinstance(edge, dict):
            continue
        eid = edge.get("edge_id")
        from_id = edge.get("from_id")
        to_id = edge.get("to_id")
        if isinstance(eid, str):
            if eid in edge_map:
                violations.append(
                    ContractViolation("DUPLICATE_EDGE_ID", f"edges[{idx}].edge_id", f"duplicate edge_id {eid!r}")
                )
            edge_map[eid] = edge

        if from_id not in node_map:
            violations.append(
                ContractViolation("MISSING_EDGE_ENDPOINT", f"edges[{idx}].from_id", f"unknown from_id {from_id!r}")
            )
        if to_id not in node_map:
            violations.append(
                ContractViolation("MISSING_EDGE_ENDPOINT", f"edges[{idx}].to_id", f"unknown to_id {to_id!r}")
            )

        # E2: Doubly-linked symmetry
        if from_id in node_map and isinstance(eid, str):
            outgoing = node_map[from_id].get("outgoing_edge_ids") or []
            if eid not in outgoing:
                violations.append(
                    ContractViolation(
                        code="ASYMMETRIC_EDGE_LINK",
                        path=f"nodes[{from_id}].outgoing_edge_ids",
                        message=f"from_node {from_id!r} missing outgoing edge_id {eid!r}",
                    )
                )
        if to_id in node_map and isinstance(eid, str):
            incoming = node_map[to_id].get("incoming_edge_ids") or []
            if eid not in incoming:
                violations.append(
                    ContractViolation(
                        code="ASYMMETRIC_EDGE_LINK",
                        path=f"nodes[{to_id}].incoming_edge_ids",
                        message=f"to_node {to_id!r} missing incoming edge_id {eid!r}",
                    )
                )

        # E1 & E4: 100% approval on deductive edges / DERIVED targets
        target_node = node_map.get(to_id)
        from_node = node_map.get(from_id)
        is_deductive = edge.get("is_deductive") is True
        target_is_derived = isinstance(target_node, dict) and target_node.get("bucket") == "DERIVED"
        docs = edge.get("edge_terms_docs") or []

        if (target_is_derived or is_deductive) and edge.get("gate_status") != "APPROVED":
            violations.append(
                ContractViolation(
                    code="UNAPPROVED_EDGE_TRANSITION",
                    path=f"edges[{idx}].gate_status",
                    message=(
                        f"E1: edge {eid!r} must have gate_status='APPROVED' "
                        f"(got {edge.get('gate_status')!r})"
                    ),
                )
            )

        if isinstance(from_node, dict) and isinstance(target_node, dict):
            edge_kind = edge.get("kind")
            if edge_kind != "motivates_bridge":
                from_bucket = from_node.get("bucket")
                from_status = from_node.get("gate_status")
                target_bucket = target_node.get("bucket")
                if from_bucket == "IMAGINED" and target_bucket != "IMAGINED":
                    violations.append(
                        ContractViolation(
                            code="UNAPPROVED_UPSTREAM_NODE",
                            path=f"edges[{idx}].from_id",
                            message=(
                                f"E1: IMAGINED node {from_id!r} cannot deductively feed "
                                f"{target_bucket!r} target {to_id!r}"
                            ),
                        )
                    )
                elif target_is_derived:
                    upstream_ok = False
                    if from_bucket == "DERIVED":
                        upstream_ok = from_status == "APPROVED"
                    elif from_bucket == "OWED":
                        upstream_ok = (
                            edge_kind == "supplies_terms"
                            and from_node.get("status_detail") == "SUPPLIED_HOST_TERMS"
                            and from_status in {"APPROVED", "OWED"}
                        )
                    if not upstream_ok:
                        violations.append(
                            ContractViolation(
                                code="UNAPPROVED_UPSTREAM_NODE",
                                path=f"edges[{idx}].from_id",
                                message=(
                                    f"E1: upstream node {from_id!r} (bucket={from_bucket!r}, "
                                    f"status_detail={from_node.get('status_detail')!r}, "
                                    f"gate_status={from_status!r}) cannot support DERIVED target "
                                    f"{to_id!r} via kind={edge_kind!r}"
                                ),
                            )
                        )
                elif (
                    edge.get("gate_status") == "APPROVED"
                    and from_status in {"BLOCKED", "QUARANTINED_UNVERIFIED", "NEEDS_RE_REVIEW"}
                ):
                    violations.append(
                        ContractViolation(
                            code="UNAPPROVED_UPSTREAM_NODE",
                            path=f"edges[{idx}].from_id",
                            message=(
                                f"E1: upstream node {from_id!r} with gate_status={from_status!r} "
                                f"cannot feed APPROVED deductive edge {eid!r}"
                            ),
                        )
                    )

        if edge.get("kind") == "motivates_bridge" and target_is_derived and edge.get("gate_status") == "APPROVED":
            # motivators may exist alongside deductive edges, but cannot be the sole incoming edge to a DERIVED node
            pass

        if is_deductive and target_is_derived and edge.get("gate_status") != "APPROVED":
            if len(docs) == 0:
                violations.append(
                    ContractViolation(
                        code="EMPTY_EDGE_TERMS_DOCS",
                        path=f"edges[{idx}].edge_terms_docs",
                        message=f"E1: deductive edge {eid!r} requires >=1 EdgeTermsDoc",
                    )
                )
            else:
                for didx, doc in enumerate(docs):
                    if isinstance(doc, dict) and doc.get("approval_status") != "APPROVED":
                        violations.append(
                            ContractViolation(
                                code="UNAPPROVED_EDGE_TERMS_DOC",
                                path=f"edges[{idx}].edge_terms_docs[{didx}].approval_status",
                                message=f"E1: doc {doc.get('doc_id')!r} has status {doc.get('approval_status')!r}, expected APPROVED",
                            )
                        )

    # E2 reverse check: no dangling edge IDs on nodes
    for nid, node in node_map.items():
        for eid in node.get("outgoing_edge_ids") or []:
            if eid not in edge_map or edge_map[eid].get("from_id") != nid:
                violations.append(
                    ContractViolation(
                        code="ASYMMETRIC_EDGE_LINK",
                        path=f"nodes[{nid}].outgoing_edge_ids",
                        message=f"dangling or mismatched outgoing edge_id {eid!r}",
                    )
                )
        for eid in node.get("incoming_edge_ids") or []:
            if eid not in edge_map or edge_map[eid].get("to_id") != nid:
                violations.append(
                    ContractViolation(
                        code="ASYMMETRIC_EDGE_LINK",
                        path=f"nodes[{nid}].incoming_edge_ids",
                        message=f"dangling or mismatched incoming edge_id {eid!r}",
                    )
                )

    # E4: A DERIVED node with incoming edges must not rely solely on motivates_bridge
    for nid, node in node_map.items():
        if node.get("bucket") == "DERIVED":
            inc_ids = node.get("incoming_edge_ids") or []
            if inc_ids:
                deductive_inc = [
                    eid
                    for eid in inc_ids
                    if eid in edge_map and edge_map[eid].get("kind") in DEDUCTIVE_EDGE_KINDS
                ]
                if not deductive_inc:
                    violations.append(
                        ContractViolation(
                            code="BRIDGE_DISCHARGING_DERIVED",
                            path=f"nodes[{nid}].incoming_edge_ids",
                            message="E4: DERIVED node cannot be supported solely by motivates_bridge edges",
                        )
                    )

    # E3: Deductive subgraph acyclicity (3-color DFS)
    adj: dict[str, list[str]] = {nid: [] for nid in node_map}
    for edge in edges_raw:
        if (
            isinstance(edge, dict)
            and edge.get("is_deductive") is True
            and edge.get("from_id") in adj
            and edge.get("to_id") in adj
        ):
            adj[edge["from_id"]].append(edge["to_id"])

    color: dict[str, int] = {}  # 0=unvisited, 1=visiting, 2=visited
    for start in adj:
        if color.get(start, 0) != 0:
            continue
        stack: list[tuple[str, int]] = [(start, 0)]
        color[start] = 1
        while stack:
            u, idx = stack[-1]
            nbrs = adj[u]
            if idx < len(nbrs):
                stack[-1] = (u, idx + 1)
                v = nbrs[idx]
                c = color.get(v, 0)
                if c == 1:
                    violations.append(
                        ContractViolation(
                            code="CYCLE_IN_DEDUCTIVE_GRAPH",
                            path=f"edges[{u}->{v}]",
                            message=f"E3: deductive cycle detected involving {u!r} -> {v!r}",
                        )
                    )
                    break
                if c == 0:
                    color[v] = 1
                    stack.append((v, 0))
            else:
                color[u] = 2
                stack.pop()

    # E9: Optional taxonomy_reviews SHA binding check
    for idx, rev in enumerate(graph.get("taxonomy_reviews") or []):
        if isinstance(rev, dict) and rev.get("node_id") in node_map:
            nid = rev["node_id"]
            node_sha = node_map[nid].get("statement_sha256")
            if rev.get("reviewed_statement_sha256") != node_sha:
                violations.append(
                    ContractViolation(
                        code="STALE_TAXONOMY_REVIEW_SHA",
                        path=f"taxonomy_reviews[{idx}]",
                        message=f"E9: review for {nid!r} bound to stale statement sha",
                    )
                )

    return ValidationResult.from_violations(violations)


def validate_gate_receipt(
    receipt: dict[str, Any],
    *,
    core_lean_only: bool = True,
) -> ValidationResult:
    """Validate fail-closed GateReceipt (all 9 checks + Lean 4.33.0 axiom constraints)."""
    violations = _schema_errors(_RECEIPT_VALIDATOR, receipt, "receipt")
    if not isinstance(receipt, dict):
        return ValidationResult.from_violations(violations)

    if not is_utc_iso_timestamp(receipt.get("evaluated_at_utc")):
        violations.append(
            ContractViolation(
                code="INVALID_TIMESTAMP",
                path="receipt.evaluated_at_utc",
                message="evaluated_at_utc must be ISO-8601 UTC timestamp",
            )
        )

    checks = receipt.get("checks")
    check_by_name: dict[str, dict[str, Any]] = {}
    if isinstance(checks, list):
        for chk in checks:
            if isinstance(chk, dict):
                chk_key = chk.get("id")
                if not (isinstance(chk_key, str) and chk_key.strip()):
                    chk_key = chk.get("name")
                if isinstance(chk_key, str) and chk_key.strip():
                    check_by_name[chk_key] = chk

    missing_checks = [name for name in REQUIRED_GATE_CHECKS if name not in check_by_name]
    if missing_checks:
        violations.append(
            ContractViolation(
                code="MISSING_GATE_CHECKS",
                path="receipt.checks",
                message=f"missing required fail-closed checks: {missing_checks}",
            )
        )

    any_failed = any(
        isinstance(chk, dict) and chk.get("status") != "PASS"
        for chk in (checks or [])
    )
    if receipt.get("status") == "PASS" and (any_failed or missing_checks):
        violations.append(
            ContractViolation(
                code="INCONSISTENT_PASS_RECEIPT",
                path="receipt.status",
                message="GateReceipt status='PASS' is forbidden when any check fails or is missing",
            )
        )

    # Lean 4.33.0 axiom and sorry check
    if "lean_verification" in receipt and receipt["lean_verification"] is not None:
        lean_info = receipt["lean_verification"]
        if not isinstance(lean_info, dict):
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path="receipt.lean_verification",
                    message="lean_verification must be an object",
                )
            )
        else:
            uses_sorry = lean_info.get("uses_sorry")
            if not isinstance(uses_sorry, bool):
                violations.append(
                    ContractViolation(
                        code="INVALID_LEAN_USES_SORRY",
                        path="receipt.lean_verification.uses_sorry",
                        message=f"uses_sorry must be a strict bool, got {uses_sorry!r}",
                    )
                )
            elif uses_sorry is True:
                violations.append(
                    ContractViolation(
                        code="LEAN_SORRY_FORBIDDEN",
                        path="receipt.lean_verification.uses_sorry",
                        message="Lean 4.33.0 verification cannot contain sorry",
                    )
                )

            toolchain = lean_info.get("toolchain")
            if toolchain is not None and (not isinstance(toolchain, str) or not toolchain.strip()):
                violations.append(
                    ContractViolation(
                        code="SCHEMA_INVALID",
                        path="receipt.lean_verification.toolchain",
                        message="toolchain must be a non-empty non-whitespace string",
                    )
                )

            parsed_axiom_lists: dict[str, list[str]] = {}
            for ax_field in ("axioms", "allowed_axioms", "used_axioms"):
                if ax_field in lean_info and lean_info[ax_field] is not None:
                    axioms = lean_info[ax_field]
                    if not isinstance(axioms, list) or not all(
                        isinstance(a, str) and bool(a.strip()) for a in axioms
                    ):
                        violations.append(
                            ContractViolation(
                                code="INVALID_LEAN_AXIOMS",
                                path=f"receipt.lean_verification.{ax_field}",
                                message=f"{ax_field} must be a list of non-empty non-whitespace strings",
                            )
                        )
                    else:
                        parsed_axiom_lists[ax_field] = axioms
                        if core_lean_only:
                            bad = set(axioms) - CORE_ALLOWED_LEAN_AXIOMS
                            forbidden_hit = set(axioms) & FORBIDDEN_CORE_LEAN_AXIOMS
                            if bad or forbidden_hit:
                                violations.append(
                                    ContractViolation(
                                        code="FORBIDDEN_LEAN_AXIOM",
                                        path=f"receipt.lean_verification.{ax_field}",
                                        message=f"core Lean allows only {sorted(CORE_ALLOWED_LEAN_AXIOMS)}, got {axioms}",
                                    )
                                )
            if "allowed_axioms" in parsed_axiom_lists:
                allowed_set = set(parsed_axiom_lists["allowed_axioms"])
                for ax_field in ("used_axioms", "axioms"):
                    if ax_field in parsed_axiom_lists:
                        disallowed = set(parsed_axiom_lists[ax_field]) - allowed_set
                        if disallowed:
                            violations.append(
                                ContractViolation(
                                    code="DISALLOWED_LEAN_AXIOM",
                                    path=f"receipt.lean_verification.{ax_field}",
                                    message=(
                                        f"{ax_field} {sorted(disallowed)} exceed declared "
                                        f"allowed_axioms {parsed_axiom_lists['allowed_axioms']}"
                                    ),
                                )
                            )

    return ValidationResult.from_violations(violations)


def validate_blob_truncation_envelope(
    blob: dict[str, Any],
    *,
    raw_bytes: bytes | None = None,
) -> ValidationResult:
    """Validate E6 >256 KB blob truncation metadata envelope."""
    violations: list[ContractViolation] = []
    if not isinstance(blob, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "blob", "blob record must be an object")]
        )
    byte_size = blob.get("byte_size")
    if not is_strict_int(byte_size) or byte_size < 0:
        violations.append(
            ContractViolation("INVALID_STRICT_INT", "blob.byte_size", "byte_size must be non-negative non-bool int")
        )
        return ValidationResult.from_violations(violations)

    storage_key = blob.get("storage_key")
    if not isinstance(storage_key, str) or not storage_key.strip():
        violations.append(
            ContractViolation(
                code="E6_MISSING_STORAGE_KEY",
                path="blob.storage_key",
                message="blob record requires non-blank storage_key",
            )
        )

    if raw_bytes is not None:
        if len(raw_bytes) != byte_size:
            violations.append(
                ContractViolation("BYTE_SIZE_MISMATCH", "blob.byte_size", f"expected {len(raw_bytes)}, got {byte_size}")
            )
        expected_sha256 = compute_sha256_bytes(raw_bytes)
        if blob.get("content_sha256") != expected_sha256:
            violations.append(
                ContractViolation(
                    code="BLOB_HASH_MISMATCH",
                    path="blob.content_sha256",
                    message=f"content_sha256 mismatch: expected {expected_sha256}, got {blob.get('content_sha256')!r}",
                )
            )
    elif not is_sha256_hex(blob.get("content_sha256")):
        violations.append(
            ContractViolation(
                code="INVALID_SHA256",
                path="blob.content_sha256",
                message="blob record requires valid 64-hex content_sha256",
            )
        )

    if byte_size > BLOB_TRUNCATION_THRESHOLD_BYTES:
        if blob.get("body_omitted") is not True:
            violations.append(
                ContractViolation("E6_BODY_NOT_OMITTED", "blob.body_omitted", "payload >256 KB must set body_omitted=True")
            )
        if blob.get("is_truncated") is not True:
            violations.append(
                ContractViolation("E6_NOT_MARKED_TRUNCATED", "blob.is_truncated", "payload >256 KB must set is_truncated=True")
            )
        excerpt = blob.get("head_excerpt")
        if not isinstance(excerpt, str) or len(excerpt.encode("utf-8")) > BLOB_HEAD_EXCERPT_BYTES:
            violations.append(
                ContractViolation(
                    code="E6_EXCERPT_BOUNDS",
                    path="blob.head_excerpt",
                    message=f"head_excerpt must be str <= {BLOB_HEAD_EXCERPT_BYTES} bytes",
                )
            )
    else:
        if blob.get("body_omitted") is True or blob.get("is_truncated") is True:
            violations.append(
                ContractViolation(
                    code="UNEXPECTED_BLOB_TRUNCATION",
                    path="blob",
                    message="payload <=256 KB must not set body_omitted=True or is_truncated=True",
                )
            )

    return ValidationResult.from_violations(violations)


def validate_ingestion_proposal(proposal: dict[str, Any]) -> ValidationResult:
    """Validate M3 IngestionProposal contract (F6, E10)."""
    violations: list[ContractViolation] = []
    if not isinstance(proposal, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "proposal", "proposal must be an object")]
        )
    for key in ("proposal_id", "source_sha256", "authority_effect", "triage_status", "new_nodes", "new_edges"):
        if key not in proposal:
            violations.append(ContractViolation("MISSING_FIELD", f"proposal.{key}", f"missing {key!r}"))
    for text_field in ("proposal_id", "triage_status"):
        val = proposal.get(text_field)
        if text_field in proposal and (not isinstance(val, str) or not val.strip()):
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path=f"proposal.{text_field}",
                    message=f"{text_field} must be a non-empty non-whitespace string",
                )
            )
    if proposal.get("triage_status") in {"APPROVED", "LEGACY_UNATTESTED"}:
        violations.append(
            ContractViolation(
                code="UNVERIFIED_INGEST_APPROVED",
                path="proposal.triage_status",
                message="ingestion proposal triage_status cannot be APPROVED or LEGACY_UNATTESTED",
            )
        )
    if not is_sha256_hex(proposal.get("source_sha256")):
        violations.append(ContractViolation("INVALID_SHA256", "proposal.source_sha256", "invalid source_sha256"))
    if proposal.get("authority_effect") != "None":
        violations.append(
            ContractViolation("AUTHORITY_EFFECT_NON_NONE", "proposal.authority_effect", "ingestion authority_effect must be 'None'")
        )

    new_nodes = proposal.get("new_nodes")
    if "new_nodes" in proposal and not isinstance(new_nodes, list):
        violations.append(ContractViolation("SCHEMA_INVALID", "proposal.new_nodes", "new_nodes must be a list"))
    for idx, node in enumerate(new_nodes if isinstance(new_nodes, list) else []):
        res = validate_dag_node_v2(node, path_prefix=f"proposal.new_nodes[{idx}]")
        violations.extend(res.violations)
        if isinstance(node, dict) and node.get("bucket") == "DERIVED":
            violations.append(
                ContractViolation(
                    code="UNVERIFIED_INGEST_DERIVED",
                    path=f"proposal.new_nodes[{idx}].bucket",
                    message="newly ingested nodes must enter as OWED/IMAGINED before F3 gate",
                )
            )
        if isinstance(node, dict) and node.get("gate_status") in {"APPROVED", "LEGACY_UNATTESTED"}:
            violations.append(
                ContractViolation(
                    code="UNVERIFIED_INGEST_APPROVED",
                    path=f"proposal.new_nodes[{idx}].gate_status",
                    message="newly ingested nodes cannot auto-approve or enter as LEGACY_UNATTESTED",
                )
            )

    new_edges = proposal.get("new_edges")
    if "new_edges" in proposal and not isinstance(new_edges, list):
        violations.append(ContractViolation("SCHEMA_INVALID", "proposal.new_edges", "new_edges must be a list"))
    for idx, edge in enumerate(new_edges if isinstance(new_edges, list) else []):
        res = validate_edge_transition_v2(edge, path_prefix=f"proposal.new_edges[{idx}]")
        violations.extend(res.violations)
        if isinstance(edge, dict) and edge.get("gate_status") in {"APPROVED", "LEGACY_UNATTESTED"}:
            violations.append(
                ContractViolation(
                    code="UNVERIFIED_INGEST_APPROVED",
                    path=f"proposal.new_edges[{idx}].gate_status",
                    message="newly ingested edges cannot auto-approve or enter as LEGACY_UNATTESTED",
                )
            )
    return ValidationResult.from_violations(violations)


def validate_paper_compile_output(output: dict[str, Any]) -> ValidationResult:
    """Validate M3 PaperCompileOutput contract (F5, E5)."""
    violations: list[ContractViolation] = []
    if not isinstance(output, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "paper", "paper compile output must be an object")]
        )
    for key in ("paper_id", "sections", "claim_cards", "claim_ledger", "references_md", "lean_census", "gate_52_receipt"):
        if key not in output:
            violations.append(ContractViolation("MISSING_FIELD", f"paper.{key}", f"missing {key!r}"))
    paper_id = output.get("paper_id")
    if "paper_id" in output and (not isinstance(paper_id, str) or not paper_id.strip()):
        violations.append(
            ContractViolation(
                code="SCHEMA_INVALID",
                path="paper.paper_id",
                message="paper_id must be a non-empty non-whitespace string",
            )
        )
    sections = output.get("sections")
    if not isinstance(sections, list) or len(sections) < 6:
        violations.append(
            ContractViolation("MISSING_6_SECTIONS", "paper.sections", "paper compile requires 6 manuscript sections")
        )

    if "claim_cards" in output:
        claim_cards = output["claim_cards"]
        if (
            not isinstance(claim_cards, list)
            or len(claim_cards) == 0
            or not all(isinstance(card, dict) for card in claim_cards)
        ):
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path="paper.claim_cards",
                    message="claim_cards must be a non-empty list of objects",
                )
            )
        else:
            for idx, card in enumerate(claim_cards):
                if card.get("claim_strength") == "ESTABLISHED" and card.get("has_owed_dependency") is True:
                    violations.append(
                        ContractViolation(
                            code="ESTABLISHED_ON_OWED",
                            path=f"paper.claim_cards[{idx}]",
                            message="F5 fail-closed: ESTABLISHED claim cannot depend on OWED node",
                        )
                    )

    if "claim_ledger" in output:
        claim_ledger = output["claim_ledger"]
        if not (
            (isinstance(claim_ledger, dict) and len(claim_ledger) > 0)
            or (isinstance(claim_ledger, str) and bool(claim_ledger.strip()))
        ):
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path="paper.claim_ledger",
                    message="claim_ledger must be a non-empty object or non-blank string",
                )
            )

    if "references_md" in output:
        refs_md = output["references_md"]
        if not isinstance(refs_md, str) or not refs_md.strip():
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path="paper.references_md",
                    message="references_md must be a non-empty non-whitespace string",
                )
            )

    for opt_md_field in ("monograph_md", "claim_ledger_yaml"):
        if opt_md_field in output:
            val = output[opt_md_field]
            if not isinstance(val, str) or not val.strip():
                violations.append(
                    ContractViolation(
                        code="SCHEMA_INVALID",
                        path=f"paper.{opt_md_field}",
                        message=f"{opt_md_field} must be a non-empty non-whitespace string",
                    )
                )

    if "lean_census" in output:
        lean_census = output["lean_census"]
        if not isinstance(lean_census, dict):
            violations.append(
                ContractViolation(
                    code="SCHEMA_INVALID",
                    path="paper.lean_census",
                    message="lean_census must be an object",
                )
            )
        else:
            sorry_count = lean_census.get("sorry_count")
            if not is_strict_int(sorry_count):
                violations.append(
                    ContractViolation(
                        code="INVALID_STRICT_INT",
                        path="paper.lean_census.sorry_count",
                        message=f"lean_census.sorry_count must be a strict non-bool int, got {sorry_count!r}",
                    )
                )
            elif sorry_count != 0:
                violations.append(
                    ContractViolation(
                        code="LEAN_CENSUS_SORRY_NONZERO",
                        path="paper.lean_census.sorry_count",
                        message=f"lean_census.sorry_count must be 0, got {sorry_count}",
                    )
                )

    if "gate_52_receipt" in output:
        receipt = output["gate_52_receipt"]
        receipt_res = validate_gate_receipt(receipt)
        violations.extend(receipt_res.violations)
        if isinstance(receipt, dict) and receipt.get("status") != "PASS":
            violations.append(
                ContractViolation(
                    code="PAPER_GATE_52_NOT_PASSED",
                    path="paper.gate_52_receipt.status",
                    message=f"52-point gate_52_receipt must have status='PASS', got {receipt.get('status')!r}",
                )
            )

    return ValidationResult.from_violations(violations)


def validate_hybrid_search_result(
    result: dict[str, Any],
    *,
    expected_subject: str | None = None,
) -> ValidationResult:
    """Validate M2 HybridSearchResult contract (F7, F10, E7)."""
    violations: list[ContractViolation] = []
    if not isinstance(result, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "search", "hybrid search result must be an object")]
        )
    snapshot_version = result.get("snapshot_version")
    if not isinstance(snapshot_version, str) or not snapshot_version.strip():
        violations.append(
            ContractViolation(
                code="MISSING_SNAPSHOT",
                path="search.snapshot_version",
                message="snapshot_version must be a non-empty non-whitespace string",
            )
        )
    if "snapshot_seq" in result and not is_strict_int(result["snapshot_seq"]):
        violations.append(ContractViolation("INVALID_STRICT_INT", "search.snapshot_seq", "snapshot_seq must be strict int"))
    hits = result.get("hits")
    if not isinstance(hits, list):
        violations.append(ContractViolation("SCHEMA_INVALID", "search.hits", "hits must be a list"))
        return ValidationResult.from_violations(violations)

    seen_versions: set[str] = set()
    for idx, hit in enumerate(hits):
        if not isinstance(hit, dict):
            violations.append(
                ContractViolation(
                    code="INVALID_SEARCH_HIT",
                    path=f"search.hits[{idx}]",
                    message="each hit must be an object",
                )
            )
            continue

        hit_sv = hit.get("snapshot_version")
        if not isinstance(hit_sv, str) or not hit_sv.strip():
            violations.append(
                ContractViolation(
                    code="MISSING_SNAPSHOT",
                    path=f"search.hits[{idx}].snapshot_version",
                    message="hit snapshot_version must be a non-empty non-whitespace string",
                )
            )
        else:
            seen_versions.add(hit_sv)

        if "subjects" in hit and hit["subjects"] is not None and not isinstance(hit["subjects"], list):
            violations.append(
                ContractViolation(
                    code="INVALID_HIT_SUBJECTS",
                    path=f"search.hits[{idx}].subjects",
                    message=f"E7: hit {hit.get('claim_id')!r} subjects must be a list, got {type(hit['subjects']).__name__}",
                )
            )
        elif expected_subject is not None:
            subjects = hit.get("subjects")
            if not isinstance(subjects, list):
                violations.append(
                    ContractViolation(
                        code="INVALID_HIT_SUBJECTS",
                        path=f"search.hits[{idx}].subjects",
                        message=f"E7: hit {hit.get('claim_id')!r} requires subjects list, got {type(subjects).__name__}",
                    )
                )
            elif expected_subject not in subjects:
                violations.append(
                    ContractViolation(
                        code="SUBJECT_FILTER_LEAK",
                        path=f"search.hits[{idx}]",
                        message=f"E7: hit {hit.get('claim_id')!r} lacks required subject {expected_subject!r}",
                    )
                )

    if len(seen_versions) > 1 or (seen_versions and seen_versions != {snapshot_version}):
        violations.append(
            ContractViolation("SNAPSHOT_MIXING", "search.hits", f"E7: cross-snapshot mixing detected: {seen_versions}")
        )
    return ValidationResult.from_violations(violations)


def validate_gap_report(report: dict[str, Any]) -> ValidationResult:
    """Validate F9 GapReport contract."""
    violations: list[ContractViolation] = []
    if not isinstance(report, dict):
        return ValidationResult.from_violations(
            [ContractViolation("SCHEMA_INVALID", "gaps", "gap report must be an object")]
        )
    sv = report.get("snapshot_version")
    if not isinstance(sv, str) or not sv.strip():
        violations.append(
            ContractViolation(
                code="MISSING_SNAPSHOT",
                path="gaps.snapshot_version",
                message="snapshot_version must be a non-empty non-whitespace string",
            )
        )
    items = report.get("gaps")
    if not isinstance(items, list):
        violations.append(ContractViolation("SCHEMA_INVALID", "gaps.gaps", "gaps must be a list"))
        return ValidationResult.from_violations(violations)
    valid_kinds = {
        "OWED",
        "LEGACY_UNATTESTED",
        "MISSING_LOCATOR",
        "HASH_MISMATCH",
        "STALE_STATEMENT_SHA",
        "ASYMMETRIC_EDGE",
        "UNAPPROVED_EDGE_DOC",
    }
    for idx, item in enumerate(items):
        if not isinstance(item, dict):
            violations.append(
                ContractViolation("INVALID_GAP_ITEM", f"gaps.gaps[{idx}]", f"gap item must be an object, got {item!r}")
            )
            continue
        gap_kind = item.get("gap_kind")
        if not isinstance(gap_kind, str) or not gap_kind.strip() or gap_kind not in valid_kinds:
            violations.append(
                ContractViolation("INVALID_GAP_KIND", f"gaps.gaps[{idx}].gap_kind", f"invalid gap_kind: {gap_kind!r}")
            )
        target_id = item.get("target_id")
        if not isinstance(target_id, str) or not target_id.strip():
            violations.append(
                ContractViolation(
                    code="MISSING_GAP_TARGET",
                    path=f"gaps.gaps[{idx}].target_id",
                    message="gap item requires non-empty non-whitespace target_id",
                )
            )
        if "detail" in item and item["detail"] is not None:
            detail = item["detail"]
            if not isinstance(detail, str) or not detail.strip():
                violations.append(
                    ContractViolation(
                        code="SCHEMA_INVALID",
                        path=f"gaps.gaps[{idx}].detail",
                        message="gap item detail must be a non-empty non-whitespace string",
                    )
                )
    return ValidationResult.from_violations(violations)
