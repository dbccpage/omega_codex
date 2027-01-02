#!/usr/bin/env python3
"""Fail-closed document control for the Swarm v2 K0-A bootstrap packet.

The module validates evidence and scope records.  It never grants filesystem,
Git, GitHub, execution, landing, or merge authority.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import re
import subprocess
import sys
import unicodedata
from collections.abc import Iterable, Mapping, Sequence
from pathlib import Path, PurePosixPath
from typing import Any, NoReturn

AUTHORITY_EFFECT = None
CREATES_EXECUTION_AUTHORITY = False

PLANNING_MANIFEST_SCHEMA = "omega.swarm.k0_a.planning_packet_manifest.v1"
CLAIM_REGISTRY_SCHEMA = "omega.swarm.bootstrap.claim_registry.v1"
OWNERSHIP_SCHEMA = "omega.swarm.bootstrap.protected_path_ownership.v1"
PROVISIONAL_CLAIM_SCHEMA = "omega.swarm.bootstrap.provisional_path_resource_claim.v1"
MANIFEST_DOMAIN = "omega.swarm.k0_a.planning_manifest.v1"
CONTROL_BUNDLE_DOMAIN = "omega.swarm.k0_a.control_bundle.v1"
EXPECTED_BASE_REF = "refs/heads/main"
GATE_SCOPE_A001 = "a001-document-control"
GATE_SCOPE_FULL_K0 = "full-k0"
GATE_SCOPES = frozenset({GATE_SCOPE_A001, GATE_SCOPE_FULL_K0})
A001_PENDING_CONTROL = "A004_T0_ENTRYPOINTS"
# The consolidation in this change moved the work unit under swarm_design_docs/
# but left this constant behind. Every control-bundle path is derived from it,
# so the first `_read_candidate_blob` of any real run refused with
# CANDIDATE_BLOB_MISSING. The tests did not catch it because their synthetic
# fixture repos declare the same stale prefix, so both sides agreed on a
# location that does not exist.
WORK_UNIT_PATH = (
    "omega_engine_ppo/_master_documents"
    "/swarm_design_docs/swarm_v2_k0"
)
MANIFEST_SELF_RELATIVE = "0_planning_documents/planning_packet_manifest.json"
PROVISIONAL_CLAIM_RELATIVE = (
    "0_planning_documents/provisional_path_and_resource_claims.json"
)
PLANNING_MANIFEST_PATH = f"{WORK_UNIT_PATH}/{MANIFEST_SELF_RELATIVE}"
PROVISIONAL_CLAIM_PATH = f"{WORK_UNIT_PATH}/{PROVISIONAL_CLAIM_RELATIVE}"
CLAIM_REGISTRY_PATH = f"{WORK_UNIT_PATH}/1_sprint_impl_documents/claim_registry_v1.json"
OWNERSHIP_PATH = (
    f"{WORK_UNIT_PATH}/1_sprint_impl_documents/protected_path_ownership_v1.json"
)
CONTROL_BUNDLE_PATHS = (
    PLANNING_MANIFEST_PATH,
    PROVISIONAL_CLAIM_PATH,
    CLAIM_REGISTRY_PATH,
    OWNERSHIP_PATH,
)
REVIEW_MODES = frozenset({"attached", "detached"})

SOURCE_SNAPSHOT_SHA256 = {
    "omega_engine_ppo/_master_documents/"
    "omega_engine_base_swarm_review_and_definition_v001.md": (
        "3ef7c66f41fed103d9782f2a062c952dc7e413ceb58eea054eb2b6cc132925a0"
    ),
    "omega_engine_ppo/_master_documents/"
    "omega_engine_plan_swarm_v002.md": (
        "e925af5938e21b7948c909363e88fcf3e5b1be998caf2bfe36a88189f9e2f058"
    ),
}

ADDENDUM_PATH = (
    "omega_engine_ppo/_master_documents/"
    "omega_engine_plan_swarm_v002_1_acceptance_addendum.md"
)
CENSUS_PATH = (
    "omega_engine_ppo/_master_documents/"
    "omega_engine_swarm_bootstrap_failure_and_census_20260809.md"
)
IDENTIFIER_REGISTRY_PATH = (
    "omega_engine_ppo/plans/sprints/"
    "swarm_integration_id_registry.md"
)

# The reviewer skill, and the implementation it must cite.
#
# The staleness check previously looked for
# `omega_engine_operations/use_cases/review_pr.py`, which does not exist. The
# skill carried the same stale path, so both sides agreed and the gate was green
# on a file that is not there -- a check confirming a shared mistake rather than
# a fact. The implementation actually lives under governance.
REVIEW_SKILL_PATH = "omega_engine_operads/skills/techne-qa-pr-reviewer/SKILL.md"
GITHUB_SKILL_PATH = "omega_engine_operads/skills/techne-github/SKILL.md"
SPRINT_EXECUTION_SKILL_PATH = "omega_engine_operads/skills/techne-sprint-execution/SKILL.md"
CANONICAL_REVIEW_IMPLEMENTATION = (
    "omega_engine_governance/infrastructure/cicd_process_flow/review_pr.py"
)
CANONICAL_LOCAL_CI_IMPLEMENTATION = "omega_engine_operations/entrypoints/local_ci.py"
DOCUMENT_CONTROL_IMPLEMENTATION = (
    "omega_engine_governance/infrastructure/swarm_control/"
    "swarm_bootstrap_document_control.py"
)

T0_MARKER = "OMEGA-T0-CONDITIONAL-V1"
T0_PENDING_STATUS = "PROPOSED_PENDING_EXTERNAL_ACCEPTANCE"
ACTIVE_T0_ENTRYPOINTS = (
    "omega_engine_operads/skills/_shared/constraints.md",
    "omega_engine_operads/skills/_shared/sprint_gates.md",
    GITHUB_SKILL_PATH,
    # `omega_engine_operads/skills/review-pr/SKILL.md` was named here but has never existed
    # on this branch or on main. Requiring it made the entrypoint validation
    # refuse with CANDIDATE_BLOB_MISSING and put an unprotectable path in
    # REQUIRED_PROTECTED_PATHS. The shipped reviewer skill is this one.
    "omega_engine_operads/skills/techne-qa-pr-reviewer/SKILL.md",
    "omega_engine_operads/skills/session/SKILL.md",
    SPRINT_EXECUTION_SKILL_PATH,
    "omega_engine_operads/workflows/sprint_execution.md",
    "omega_engine_ppo/plans/epics/README.md",
)

REQUIRED_PROTECTED_PATHS = frozenset(
    {
        ".gitattributes",
        *ACTIVE_T0_ENTRYPOINTS,
        "omega_engine_governance/contracts/__init__.py",
        "omega_engine_governance/contracts/import_boundary/__main__.py",
        "omega_engine_governance/contracts/swarm/__init__.py",
        "omega_engine_governance/contracts/swarm/bootstrap_v1.py",
        "omega_engine_operations/infrastructure/cicd/local_ci_execution.py",
        "omega_engine_operations/infrastructure/cicd/local_ci_host.py",
        "omega_engine_operations/infrastructure/cicd/local_ci_repository.py",
        "omega_engine_operations/infrastructure/cicd/local_ci_runtime.py",
        "omega_engine_operations/entrypoints/local_ci_receipt_verifier.py",
        CANONICAL_REVIEW_IMPLEMENTATION,
        DOCUMENT_CONTROL_IMPLEMENTATION,
        ADDENDUM_PATH,
        IDENTIFIER_REGISTRY_PATH,
        *CONTROL_BUNDLE_PATHS,
    }
)

_SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
_OID_RE = re.compile(r"^[0-9a-f]{40}$")
_DRIVE_RE = re.compile(r"^[A-Za-z]:")
_GLOB_CHARS = frozenset("*?[]{}")
_FORBIDDEN_GIT_ENVIRONMENT = frozenset(
    {
        "GIT_ALTERNATE_OBJECT_DIRECTORIES",
        "GIT_CEILING_DIRECTORIES",
        "GIT_COMMON_DIR",
        "GIT_CONFIG",
        "GIT_CONFIG_COUNT",
        "GIT_CONFIG_GLOBAL",
        "GIT_CONFIG_NOSYSTEM",
        "GIT_CONFIG_PARAMETERS",
        "GIT_CONFIG_SYSTEM",
        "GIT_DIR",
        "GIT_DISCOVERY_ACROSS_FILESYSTEM",
        "GIT_INDEX_FILE",
        "GIT_NAMESPACE",
        "GIT_OBJECT_DIRECTORY",
        "GIT_PREFIX",
        "GIT_QUARANTINE_PATH",
        "GIT_REPLACE_REF_BASE",
        "GIT_SHALLOW_FILE",
        "GIT_WORK_TREE",
    }
)
_FORBIDDEN_GIT_ENVIRONMENT_PREFIXES = (
    "GIT_CONFIG_KEY_",
    "GIT_CONFIG_VALUE_",
)


class DocumentControlError(ValueError):
    """A stable, typed K0-A document-control refusal."""

    def __init__(self, code: str, message: str) -> None:
        self.code = code
        self.message = message
        super().__init__(f"{code}: {message}")


def _refuse(code: str, message: str) -> NoReturn:
    raise DocumentControlError(code, message)


def _reject_duplicate_key(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        if key in result:
            _refuse("JSON_DUPLICATE_KEY", f"duplicate JSON key {key!r}")
        result[key] = value
    return result


def _reject_float(value: str) -> NoReturn:
    _refuse("JSON_FLOAT_FORBIDDEN", f"JSON floating-point value {value!r} is forbidden")


def _read_source_bytes(source: str | Path | bytes | bytearray) -> bytes:
    if isinstance(source, (bytes, bytearray)):
        return bytes(source)
    try:
        return Path(source).read_bytes()
    except OSError as exc:
        _refuse("READ_FAILED", f"could not read {source!s}: {exc}")


def load_exact_json_object(
    source: str | Path | bytes | bytearray,
) -> dict[str, Any]:
    """Load one strict UTF-8 JSON object, refusing ambiguity and lossy forms."""

    raw = _read_source_bytes(source)
    if raw.startswith(b"\xef\xbb\xbf"):
        _refuse("JSON_BOM_FORBIDDEN", "UTF-8 BOM is forbidden")
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        _refuse("JSON_NOT_UTF8", f"JSON is not strict UTF-8: {exc}")
    if unicodedata.normalize("NFC", text) != text:
        _refuse("JSON_NOT_NFC", "JSON strings and keys must already be NFC")
    try:
        value = json.loads(
            text,
            object_pairs_hook=_reject_duplicate_key,
            parse_float=_reject_float,
            parse_constant=_reject_float,
        )
    except DocumentControlError:
        raise
    except json.JSONDecodeError as exc:
        _refuse("JSON_MALFORMED", f"malformed JSON: {exc.msg} at {exc.pos}")
    if not isinstance(value, dict):
        _refuse("JSON_TOP_LEVEL_NOT_OBJECT", "top-level JSON value must be an object")
    return value


def _require_exact_keys(
    record: Mapping[str, Any], expected: set[str], *, context: str
) -> None:
    actual = set(record)
    if actual != expected:
        missing = sorted(expected - actual)
        extra = sorted(actual - expected)
        _refuse(
            "SCHEMA_KEYS_MISMATCH",
            f"{context} keys mismatch; missing={missing}, extra={extra}",
        )


def _validate_authority_null(value: Any, *, context: str = "record") -> None:
    if isinstance(value, Mapping):
        if "authority_effect" in value and value["authority_effect"] is not None:
            _refuse(
                "AUTHORITY_EFFECT_FORBIDDEN",
                f"{context}.authority_effect must be null",
            )
        if value.get("creates_execution_authority", False) is not False:
            _refuse(
                "EXECUTION_AUTHORITY_FORBIDDEN",
                f"{context}.creates_execution_authority must be false",
            )
        for key, nested in value.items():
            _validate_authority_null(nested, context=f"{context}.{key}")
    elif isinstance(value, list):
        for index, nested in enumerate(value):
            _validate_authority_null(nested, context=f"{context}[{index}]")


def _require_machine_header(record: Mapping[str, Any], *, context: str) -> None:
    if "authority_effect" not in record:
        _refuse("AUTHORITY_FIELD_MISSING", f"{context}.authority_effect is required")
    if "creates_execution_authority" not in record:
        _refuse(
            "EXECUTION_AUTHORITY_FIELD_MISSING",
            f"{context}.creates_execution_authority is required",
        )
    _validate_authority_null(record, context=context)


def _ordinal(values: Iterable[str]) -> list[str]:
    return sorted(values, key=lambda item: item.encode("utf-8"))


def _validate_normalized_path(value: Any, *, context: str) -> str:
    if not isinstance(value, str) or not value:
        _refuse("PATH_INVALID", f"{context} must be a non-empty string")
    forbidden = [
        f"U+{ord(char):04X}"
        for char in value
        if unicodedata.category(char) in {"Cc", "Cf"}
    ]
    if forbidden:
        _refuse(
            "PATH_CONTROL_CHARACTER",
            f"{context} contains forbidden control/format characters {forbidden}",
        )
    if unicodedata.normalize("NFC", value) != value:
        _refuse("PATH_NOT_NFC", f"{context} must already be NFC")
    if "\\" in value or value.startswith("//") or _DRIVE_RE.match(value):
        _refuse(
            "PATH_PLATFORM_ABSOLUTE",
            f"{context} must be a repository-relative POSIX path: {value!r}",
        )
    if value.startswith("/") or any(char in value for char in _GLOB_CHARS):
        _refuse("PATH_BROAD_OR_ABSOLUTE", f"{context} is not finite: {value!r}")
    path = PurePosixPath(value)
    if any(part in {"", ".", ".."} for part in value.split("/")):
        _refuse("PATH_NOT_NORMALIZED", f"{context} is not normalized: {value!r}")
    if path.is_absolute() or path.as_posix() != value:
        _refuse("PATH_NOT_NORMALIZED", f"{context} is not normalized: {value!r}")
    return value


def _validate_sorted_unique_paths(values: Any, *, context: str) -> tuple[str, ...]:
    if not isinstance(values, list):
        _refuse("PATH_LIST_INVALID", f"{context} must be an array")
    paths = tuple(
        _validate_normalized_path(value, context=f"{context}[{index}]")
        for index, value in enumerate(values)
    )
    if list(paths) != _ordinal(paths):
        _refuse("PATH_ORDER_INVALID", f"{context} must use ordinal UTF-8 ordering")
    if len(set(paths)) != len(paths):
        _refuse("PATH_DUPLICATE", f"{context} contains a duplicate path")
    folded: dict[str, str] = {}
    for path in paths:
        key = path.casefold()
        prior = folded.get(key)
        if prior is not None:
            _refuse(
                "PATH_CASEFOLD_COLLISION",
                f"{context} contains Windows-casefold collision {prior!r} / {path!r}",
            )
        folded[key] = path
    return paths


def _validate_unique_paths_any_order(values: Any, *, context: str) -> tuple[str, ...]:
    """Validate a frozen pre-canonical path list without rewriting its order."""

    if not isinstance(values, list):
        _refuse("PATH_LIST_INVALID", f"{context} must be an array")
    paths = tuple(
        _validate_normalized_path(value, context=f"{context}[{index}]")
        for index, value in enumerate(values)
    )
    if len(paths) != len(set(paths)):
        _refuse("PATH_DUPLICATE", f"{context} contains a duplicate path")
    folded: dict[str, str] = {}
    for path in paths:
        prior = folded.get(path.casefold())
        if prior is not None:
            _refuse(
                "PATH_CASEFOLD_COLLISION",
                f"{context} contains Windows-casefold collision {prior!r} / {path!r}",
            )
        folded[path.casefold()] = path
    return paths


def _validate_no_path_overlap(paths: Iterable[str], *, context: str) -> None:
    ordered = sorted(
        paths, key=lambda item: (len(PurePosixPath(item).parts), item.casefold())
    )
    seen: dict[str, str] = {}
    for path in ordered:
        folded = path.casefold()
        if folded in seen:
            _refuse(
                "PATH_CASEFOLD_COLLISION",
                f"{context} contains collision {seen[folded]!r} / {path!r}",
            )
        parts = PurePosixPath(folded).parts
        for length in range(1, len(parts)):
            ancestor = PurePosixPath(*parts[:length]).as_posix()
            if ancestor in seen:
                _refuse(
                    "PATH_ANCESTOR_DESCENDANT_OVERLAP",
                    f"{context} overlaps {seen[ancestor]!r} and {path!r}",
                )
        seen[folded] = path


def _require_oid(value: Any, *, context: str) -> str:
    if not isinstance(value, str) or not _OID_RE.fullmatch(value):
        _refuse("OID_INVALID", f"{context} must be lowercase 40-hex")
    return value


def _require_sha256(value: Any, *, context: str) -> str:
    if not isinstance(value, str) or not _SHA256_RE.fullmatch(value):
        _refuse("SHA256_INVALID", f"{context} must be lowercase 64-hex")
    return value


def _require_gate_scope(value: Any) -> str:
    if not isinstance(value, str) or value not in GATE_SCOPES:
        _refuse(
            "GATE_SCOPE_INVALID",
            "gate_scope must be exactly 'a001-document-control' or 'full-k0'",
        )
    return value


def _hardened_git_environment() -> dict[str, str]:
    environment = dict(os.environ)
    forbidden = sorted(
        key
        for key in environment
        if key.upper() in _FORBIDDEN_GIT_ENVIRONMENT
        or key.upper().startswith(_FORBIDDEN_GIT_ENVIRONMENT_PREFIXES)
    )
    for key in forbidden:
        environment.pop(key, None)
    if forbidden:
        _refuse(
            "GIT_ENVIRONMENT_OVERRIDE_REFUSED",
            f"forbidden Git environment overrides are present: {forbidden}",
        )
    environment["GIT_NO_REPLACE_OBJECTS"] = "1"
    return environment


def _run_hardened_git(
    repository: Path,
    *args: str,
    stdin: bytes | None = None,
    allowed_returncodes: frozenset[int] = frozenset({0}),
) -> subprocess.CompletedProcess[bytes]:
    try:
        result = subprocess.run(
            ["git", "--no-replace-objects", *args],
            cwd=repository,
            input=stdin,
            capture_output=True,
            check=False,
            env=_hardened_git_environment(),
        )
    except OSError as exc:
        _refuse("GIT_EXECUTION_FAILED", f"could not execute git: {exc}")
    if result.returncode not in allowed_returncodes:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        _refuse("GIT_COMMAND_FAILED", f"git {' '.join(args)} failed: {detail}")
    return result


def _run_git(repository: Path, *args: str, stdin: bytes | None = None) -> bytes:
    return _run_hardened_git(repository, *args, stdin=stdin).stdout


def _resolve_commit(repository: Path, revision: str) -> str:
    raw = _run_git(repository, "rev-parse", "--verify", f"{revision}^{{commit}}")
    oid = raw.decode("ascii", errors="strict").strip()
    return _require_oid(oid, context=f"resolved revision {revision!r}")


def _observe_symbolic_head(repository: Path) -> str | None:
    result = _run_hardened_git(
        repository,
        "symbolic-ref",
        "--quiet",
        "HEAD",
        allowed_returncodes=frozenset({0, 1}),
    )
    if result.returncode == 1:
        return None
    if result.returncode != 0:
        detail = result.stderr.decode("utf-8", errors="replace").strip()
        _refuse(
            "BRANCH_OBSERVATION_FAILED", f"could not observe symbolic HEAD: {detail}"
        )
    try:
        return result.stdout.decode("utf-8", errors="strict").strip()
    except UnicodeDecodeError as exc:
        _refuse("BRANCH_OBSERVATION_FAILED", f"symbolic HEAD was not UTF-8: {exc}")


def _validate_repository_object_floor(repository: Path) -> None:
    replacement_refs = _run_git(
        repository,
        "for-each-ref",
        "--format=%(refname)",
        "refs/replace/",
    )
    if replacement_refs.strip():
        _refuse(
            "GIT_REPLACEMENT_REFS_PRESENT",
            "refs/replace/* hidden object substitutions are forbidden",
        )
    shallow = _run_git(repository, "rev-parse", "--is-shallow-repository")
    try:
        shallow_text = shallow.decode("ascii", errors="strict").strip()
    except UnicodeDecodeError as exc:
        _refuse("SHALLOW_STATE_INVALID", f"shallow state was not ASCII: {exc}")
    if shallow_text not in {"true", "false"}:
        _refuse("SHALLOW_STATE_INVALID", f"unexpected shallow state {shallow_text!r}")
    if shallow_text == "true":
        _refuse(
            "SHALLOW_REPOSITORY_REFUSED",
            "shallow history cannot establish complete ancestry and diff observation",
        )


PLANNING_ROOT = "omega_engine_ppo/_master_documents"


def _require_planning_root(repository: Path, revision: str) -> None:
    raw = _run_git(repository, "ls-tree", "-d", "-z", revision, "--", PLANNING_ROOT)
    rows = [row for row in raw.split(b"\0") if row]
    if len(rows) != 1 or b"\t" not in rows[0]:
        _refuse("PLANNING_PATH_MISSING", f"{revision}:{PLANNING_ROOT} is not one tree entry")
    metadata, encoded_path = rows[0].split(b"\t", 1)
    try:
        mode, object_type, _ = metadata.decode("ascii").split(" ", 2)
        actual_path = encoded_path.decode("utf-8", errors="strict")
    except (UnicodeDecodeError, ValueError):
        _refuse("PLANNING_PATH_MISSING", f"{revision}:{PLANNING_ROOT} is not a valid tree entry")
    if mode != "040000" or object_type != "tree" or actual_path != PLANNING_ROOT:
        _refuse("PLANNING_PATH_MISSING", f"{revision}:{PLANNING_ROOT} is not a tree")


def _read_candidate_blob(
    repository: Path, revision: str, path: str
) -> tuple[str, bytes]:
    raw = _run_git(repository, "ls-tree", "-z", revision, "--", path)
    rows = [row for row in raw.split(b"\0") if row]
    if len(rows) != 1 or b"\t" not in rows[0]:
        _refuse("CANDIDATE_BLOB_MISSING", f"{revision}:{path} is not one tree entry")
    metadata, encoded_path = rows[0].split(b"\t", 1)
    try:
        actual_path = encoded_path.decode("utf-8", errors="strict")
        mode, object_type, oid = metadata.decode("ascii").split(" ", 2)
    except (UnicodeDecodeError, ValueError) as exc:
        _refuse("CANDIDATE_TREE_ENTRY_INVALID", f"invalid tree entry for {path}: {exc}")
    if actual_path != path or object_type != "blob" or mode not in {"100644", "100755"}:
        _refuse("CANDIDATE_TREE_ENTRY_INVALID", f"unexpected tree entry for {path}")
    blob = _run_git(repository, "cat-file", "blob", oid)
    return oid, blob


def _require_canonical_locator(
    value: str | Path, expected: str, *, context: str
) -> str:
    if not isinstance(value, str):
        _refuse("LOCATOR_TYPE_INVALID", f"{context} must be an exact string")
    _validate_normalized_path(value, context=context)
    if value != expected:
        _refuse(
            "NONCANONICAL_CONTROL_LOCATOR",
            f"{context} must equal {expected!r}; got {value!r}",
        )
    return value


def _read_candidate_json_object(
    repository: Path, candidate_oid: str, path: str
) -> dict[str, Any]:
    """Load one canonical control record from an exact candidate Git blob."""

    canonical_path = _validate_normalized_path(path, context="candidate JSON path")
    _, blob = _read_candidate_blob(repository, candidate_oid, canonical_path)
    return load_exact_json_object(blob)


def compute_k0_a_control_bundle(
    repository: str | Path, *, candidate_oid: str
) -> dict[str, Any]:
    """Measure the four canonical control blobs without parsing their content."""

    root = Path(repository).resolve()
    _require_oid(candidate_oid, context="candidate_oid")
    _validate_repository_object_floor(root)
    resolved_candidate = _resolve_commit(root, candidate_oid)
    if resolved_candidate != candidate_oid:
        _refuse("CANDIDATE_OID_MISMATCH", "candidate OID did not resolve exactly")
    _require_planning_root(root, candidate_oid)
    entries: list[dict[str, Any]] = []
    rows: list[bytes] = []
    for path in _ordinal(CONTROL_BUNDLE_PATHS):
        oid, blob = _read_candidate_blob(root, candidate_oid, path)
        sha256 = hashlib.sha256(blob).hexdigest()
        size = len(blob)
        rows.append(f"{path}\t{oid}\t{sha256}\t{size}\n".encode())
        entries.append(
            {
                "path": path,
                "blob_oid": oid,
                "sha256": sha256,
                "bytes": size,
                "authority_effect": AUTHORITY_EFFECT,
                "creates_execution_authority": CREATES_EXECUTION_AUTHORITY,
            }
        )
    digest_input = CONTROL_BUNDLE_DOMAIN.encode("utf-8") + b"\n" + b"".join(rows)
    return {
        "schema": "omega.swarm.k0_a.control_bundle_report.v1",
        "domain": CONTROL_BUNDLE_DOMAIN,
        "algorithm": (
            "sha256(utf8(domain) || LF || ordinal "
            "path<TAB>blob_oid<TAB>sha256<TAB>bytes<LF> rows)"
        ),
        "candidate_oid": candidate_oid,
        "control_bundle_sha256": hashlib.sha256(digest_input).hexdigest(),
        "entries": entries,
        "authority_effect": AUTHORITY_EFFECT,
        "creates_execution_authority": CREATES_EXECUTION_AUTHORITY,
    }


def _validate_external_bindings(
    repository: Path,
    *,
    candidate_oid: str,
    expected_base_oid: str,
    expected_base_ref: str,
    expected_branch: str,
    expected_repository: str,
    review_mode: str,
) -> None:
    _require_oid(candidate_oid, context="candidate_oid")
    _require_oid(expected_base_oid, context="expected_base_oid")
    if expected_base_ref != EXPECTED_BASE_REF:
        _refuse(
            "BASE_REF_INVALID",
            f"K0-A expected_base_ref must be {EXPECTED_BASE_REF!r}",
        )
    if not isinstance(review_mode, str) or review_mode not in REVIEW_MODES:
        _refuse(
            "REVIEW_MODE_INVALID",
            "review_mode must be exactly 'attached' or 'detached'",
        )
    _validate_normalized_path(expected_branch, context="expected_branch")
    if not isinstance(expected_repository, str) or not re.fullmatch(
        r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", expected_repository
    ):
        _refuse(
            "REPOSITORY_IDENTITY_INVALID",
            "expected_repository must be an exact owner/name identity",
        )

    resolved_candidate = _resolve_commit(repository, candidate_oid)
    if resolved_candidate != candidate_oid:
        _refuse("CANDIDATE_OID_MISMATCH", "candidate OID did not resolve exactly")
    actual_head = _resolve_commit(repository, "HEAD")
    if actual_head != candidate_oid:
        _refuse(
            "STALE_HEAD",
            f"actual HEAD {actual_head} does not equal candidate {candidate_oid}",
        )
    actual_base = _resolve_commit(repository, expected_base_ref)
    if actual_base != expected_base_oid:
        _refuse(
            "BASE_REF_OID_MISMATCH",
            f"{expected_base_ref} resolved to {actual_base}, expected {expected_base_oid}",
        )
    expected_branch_ref = f"refs/heads/{expected_branch}"
    actual_branch_oid = _resolve_commit(repository, expected_branch_ref)
    if actual_branch_oid != candidate_oid:
        _refuse(
            "BRANCH_REF_OID_MISMATCH",
            f"{expected_branch_ref} resolved to {actual_branch_oid}, expected {candidate_oid}",
        )
    symbolic_head = _observe_symbolic_head(repository)
    if review_mode == "attached" and symbolic_head != expected_branch_ref:
        _refuse(
            "ATTACHED_BRANCH_MISMATCH",
            f"symbolic HEAD {symbolic_head!r} does not equal {expected_branch_ref!r}",
        )
    if review_mode == "detached" and symbolic_head is not None:
        _refuse(
            "DETACHED_MODE_REQUIRES_DETACHED_HEAD",
            f"symbolic HEAD is attached to {symbolic_head!r}",
        )


def _validate_record_binding(
    record: Mapping[str, Any],
    *,
    context: str,
    expected_repository: str,
    expected_base_oid: str,
    expected_branch: str,
    expected_base_ref: str | None = None,
) -> None:
    expected_fields = {
        "repository": expected_repository,
        "base_oid": expected_base_oid,
        "branch": expected_branch,
    }
    if expected_base_ref is not None:
        expected_fields["base_ref"] = expected_base_ref
    for field, expected in expected_fields.items():
        if record.get(field) != expected:
            _refuse(
                "CANDIDATE_RECORD_BINDING_MISMATCH",
                f"{context}.{field} does not match the external binding",
            )


def _validate_clean_filter_identity(
    repository: Path, *, path: str, oid: str, blob: bytes
) -> None:
    filtered_oid = (
        _run_git(
            repository,
            "hash-object",
            f"--path={path}",
            "--stdin",
            stdin=blob,
        )
        .decode("ascii")
        .strip()
    )
    if filtered_oid != oid:
        _refuse(
            "ATTRIBUTE_NORMALIZATION_DRIFT",
            f"clean-filter bytes differ from candidate blob for {path}",
        )


def _manifest_domain_bytes(domain: str, entries: Sequence[Mapping[str, Any]]) -> bytes:
    rows = [f"{entry['path']}\t{entry['sha256']}\n".encode() for entry in entries]
    return domain.encode("utf-8") + b"\n" + b"".join(rows)


def validate_planning_packet_manifest(
    manifest: Mapping[str, Any],
    *,
    repository: str | Path,
    candidate_ref: str = "HEAD",
    expected_head: str | None = None,
) -> dict[str, Any]:
    """Validate the manifest algorithm and every exact candidate-tree blob."""

    _require_exact_keys(
        manifest,
        {
            "schema",
            "authority_effect",
            "creates_execution_authority",
            "repository",
            "base_oid",
            "branch",
            "algorithm",
            "domain",
            "entry_byte_domain",
            "path_order",
            "row_format",
            "domain_termination",
            "terminal_lf",
            "aggregate_sha256",
            "self_path_excluded",
            "entries",
        },
        context="planning manifest",
    )
    _require_machine_header(manifest, context="planning manifest")
    if manifest["schema"] != PLANNING_MANIFEST_SCHEMA:
        _refuse("MANIFEST_SCHEMA_INVALID", "unexpected planning manifest schema")
    _require_oid(manifest["base_oid"], context="planning manifest.base_oid")
    _require_sha256(
        manifest["aggregate_sha256"], context="planning manifest.aggregate_sha256"
    )
    if not isinstance(manifest["repository"], str) or not manifest["repository"]:
        _refuse("MANIFEST_REPOSITORY_INVALID", "manifest repository is required")
    if not isinstance(manifest["branch"], str) or not manifest["branch"]:
        _refuse("MANIFEST_BRANCH_INVALID", "manifest branch is required")
    if manifest["domain"] != MANIFEST_DOMAIN:
        _refuse("MANIFEST_DOMAIN_INVALID", "unexpected planning manifest domain")
    expected_algorithm = {
        "algorithm": "sha256(utf8(domain) || LF || ordered rows)",
        "entry_byte_domain": "sha256(exact candidate-tree blob bytes)",
        "path_order": "ordinal unsigned UTF-8 byte order",
        "row_format": "path<TAB>lowercase_sha256<LF>",
        "domain_termination": "exactly one LF before the first row",
        "terminal_lf": True,
    }
    for field, expected in expected_algorithm.items():
        if manifest[field] != expected:
            _refuse("MANIFEST_ALGORITHM_INVALID", f"unexpected {field}")

    repository_path = Path(repository).resolve()
    candidate_oid = _resolve_commit(repository_path, candidate_ref)
    if expected_head is not None:
        expected_oid = _resolve_commit(repository_path, expected_head)
        if candidate_oid != expected_oid:
            _refuse(
                "STALE_HEAD",
                f"candidate {candidate_oid} does not equal expected head {expected_oid}",
            )

    entries_value = manifest["entries"]
    if not isinstance(entries_value, list) or not entries_value:
        _refuse("MANIFEST_ENTRIES_INVALID", "manifest entries must be non-empty")
    validated_entries: list[dict[str, Any]] = []
    for index, entry in enumerate(entries_value):
        if not isinstance(entry, Mapping):
            _refuse("MANIFEST_ENTRY_INVALID", f"entry {index} must be an object")
        _require_exact_keys(
            entry, {"path", "bytes", "sha256"}, context=f"entry {index}"
        )
        path = _validate_normalized_path(entry["path"], context=f"entry {index}.path")
        if path == manifest["self_path_excluded"]:
            _refuse("MANIFEST_SELF_INCLUDED", "manifest cannot cover its own bytes")
        size = entry["bytes"]
        if type(size) is not int or size < 0:
            _refuse(
                "MANIFEST_SIZE_INVALID", f"entry {index}.bytes must be non-negative"
            )
        sha256 = _require_sha256(entry["sha256"], context=f"entry {index}.sha256")
        validated_entries.append({"path": path, "bytes": size, "sha256": sha256})

    paths = [entry["path"] for entry in validated_entries]
    if paths != _ordinal(paths) or len(paths) != len(set(paths)):
        _refuse(
            "MANIFEST_PATH_ORDER_INVALID", "manifest paths must be unique ordinal UTF-8"
        )
    _validate_no_path_overlap(paths, context="planning manifest")
    self_path = _validate_normalized_path(
        manifest["self_path_excluded"], context="manifest.self_path_excluded"
    )
    if not self_path.endswith(MANIFEST_SELF_RELATIVE):
        _refuse("MANIFEST_SELF_PATH_INVALID", "unexpected manifest self path")

    for entry in validated_entries:
        oid, blob = _read_candidate_blob(repository_path, candidate_oid, entry["path"])
        actual_sha = hashlib.sha256(blob).hexdigest()
        if len(blob) != entry["bytes"] or actual_sha != entry["sha256"]:
            _refuse(
                "MANIFEST_CONTENT_DRIFT", f"candidate blob drift at {entry['path']}"
            )
        _validate_clean_filter_identity(
            repository_path, path=entry["path"], oid=oid, blob=blob
        )

    digest = hashlib.sha256(
        _manifest_domain_bytes(str(manifest["domain"]), validated_entries)
    ).hexdigest()
    if digest != manifest["aggregate_sha256"]:
        _refuse("MANIFEST_DIGEST_MISMATCH", "planning aggregate digest mismatch")

    for path, expected_sha in SOURCE_SNAPSHOT_SHA256.items():
        matching = [entry for entry in validated_entries if entry["path"] == path]
        if len(matching) != 1 or matching[0]["sha256"] != expected_sha:
            _refuse(
                "SOURCE_BINDING_MISSING", f"manifest does not bind exact source {path}"
            )

    return {
        "authority_effect": AUTHORITY_EFFECT,
        "creates_execution_authority": CREATES_EXECUTION_AUTHORITY,
        "candidate_oid": candidate_oid,
        "aggregate_sha256": digest,
        "entry_count": len(validated_entries),
    }


def _validate_resource_list(values: Any, *, context: str) -> tuple[str, ...]:
    if not isinstance(values, list):
        _refuse("RESOURCE_LIST_INVALID", f"{context} must be an array")
    result: list[str] = []
    for index, value in enumerate(values):
        if not isinstance(value, str) or not value.startswith("resource://"):
            _refuse("RESOURCE_INVALID", f"{context}[{index}] must be a resource URI")
        if any(char in value for char in _GLOB_CHARS) or "\\" in value:
            _refuse("RESOURCE_NOT_FINITE", f"{context}[{index}] is not finite")
        result.append(value)
    if result != sorted(result) or len(result) != len(set(result)):
        _refuse("RESOURCE_ORDER_INVALID", f"{context} must be sorted and unique")
    return tuple(result)


def validate_claim_registry(
    record: Mapping[str, Any],
    *,
    expected_repository: str | None = None,
    expected_base_ref: str | None = None,
    expected_base_oid: str | None = None,
    expected_branch: str | None = None,
    changed_paths: Iterable[str] | None = None,
) -> frozenset[str]:
    """Validate finite, single-owner K0-A write claims."""

    _require_exact_keys(
        record,
        {
            "schema",
            "status",
            "authority_effect",
            "creates_execution_authority",
            "repository",
            "base_ref",
            "base_oid",
            "branch",
            "maximum_repository_writers",
            "source_snapshots",
            "claims",
            "independent_reviewer_owned_paths",
            "forbidden_paths",
        },
        context="claim registry",
    )
    _require_machine_header(record, context="claim registry")
    if record["schema"] != CLAIM_REGISTRY_SCHEMA:
        _refuse("CLAIM_SCHEMA_INVALID", "unexpected claim-registry schema")
    if record["status"] != "ACTIVE_K0_A_SERIAL_IMPLEMENTATION":
        _refuse("CLAIM_STATUS_INVALID", "claim registry is not active for K0-A")
    if (
        type(record["maximum_repository_writers"]) is not int
        or record["maximum_repository_writers"] != 1
    ):
        _refuse("WRITER_CEILING_INVALID", "K0-A permits exactly one repository writer")
    base_oid = _require_oid(record["base_oid"], context="claim registry.base_oid")
    for field, expected in (
        ("repository", expected_repository),
        ("base_ref", expected_base_ref),
        ("base_oid", expected_base_oid),
        ("branch", expected_branch),
    ):
        if expected is not None and record[field] != expected:
            _refuse(
                "CLAIM_BINDING_MISMATCH", f"claim {field} does not match expected value"
            )

    sources = record["source_snapshots"]
    if not isinstance(sources, list):
        _refuse("SOURCE_SNAPSHOTS_INVALID", "source_snapshots must be an array")
    source_paths: list[str] = []
    source_map: dict[str, str] = {}
    for index, source in enumerate(sources):
        if not isinstance(source, Mapping):
            _refuse(
                "SOURCE_SNAPSHOT_INVALID", f"source snapshot {index} must be an object"
            )
        _require_exact_keys(
            source,
            {
                "path",
                "sha256",
                "mode",
                "authority_effect",
                "creates_execution_authority",
            },
            context=f"source snapshot {index}",
        )
        _require_machine_header(source, context=f"source snapshot {index}")
        path = _validate_normalized_path(source["path"], context=f"source {index}.path")
        sha = _require_sha256(source["sha256"], context=f"source {index}.sha256")
        if source["mode"] != "IMPORT_EXACT_BYTES_ONLY":
            _refuse("SOURCE_MODE_INVALID", f"source {path} must remain exact bytes")
        source_paths.append(path)
        source_map[path] = sha
    if source_paths != _ordinal(source_paths) or len(source_map) != len(source_paths):
        _refuse("SOURCE_ORDER_INVALID", "source snapshots must be unique ordinal UTF-8")
    if source_map != SOURCE_SNAPSHOT_SHA256:
        _refuse("SOURCE_BINDING_MISMATCH", "claim registry source bindings changed")

    claims = record["claims"]
    if not isinstance(claims, list) or not claims:
        _refuse("CLAIMS_INVALID", "claims must be a non-empty array")
    claim_ids: list[str] = []
    all_write_paths: list[str] = []
    exclusive_resources: set[str] = set()
    for index, claim in enumerate(claims):
        if not isinstance(claim, Mapping):
            _refuse("CLAIM_INVALID", f"claim {index} must be an object")
        _require_exact_keys(
            claim,
            {
                "claim_id",
                "owner_role",
                "status",
                "authority_effect",
                "creates_execution_authority",
                "write_paths",
                "exclusive_resources",
                "read_only_resources",
            },
            context=f"claim {index}",
        )
        _require_machine_header(claim, context=f"claim {index}")
        claim_id = claim["claim_id"]
        owner_role = claim["owner_role"]
        if not isinstance(claim_id, str) or not claim_id:
            _refuse("CLAIM_ID_INVALID", f"claim {index} has invalid claim_id")
        if not isinstance(owner_role, str) or not owner_role:
            _refuse("CLAIM_OWNER_INVALID", f"claim {claim_id} has no owner")
        if claim["status"] != "ACTIVE":
            _refuse("CLAIM_ITEM_STATUS_INVALID", f"claim {claim_id} is not active")
        claim_ids.append(claim_id)
        write_paths = _validate_sorted_unique_paths(
            claim["write_paths"], context=f"claim {claim_id}.write_paths"
        )
        all_write_paths.extend(write_paths)
        exclusive = _validate_resource_list(
            claim["exclusive_resources"],
            context=f"claim {claim_id}.exclusive_resources",
        )
        _validate_resource_list(
            claim["read_only_resources"],
            context=f"claim {claim_id}.read_only_resources",
        )
        overlap = exclusive_resources.intersection(exclusive)
        if overlap:
            _refuse(
                "RESOURCE_OWNER_COLLISION", f"multiple claims own {sorted(overlap)}"
            )
        exclusive_resources.update(exclusive)
    if claim_ids != sorted(claim_ids) or len(claim_ids) != len(set(claim_ids)):
        _refuse("CLAIM_ID_ORDER_INVALID", "claim IDs must be sorted and unique")
    _validate_no_path_overlap(all_write_paths, context="claim registry write paths")

    reviewer_paths = _validate_sorted_unique_paths(
        record["independent_reviewer_owned_paths"],
        context="claim registry.independent_reviewer_owned_paths",
    )
    forbidden_paths = _validate_sorted_unique_paths(
        record["forbidden_paths"], context="claim registry.forbidden_paths"
    )
    admitted = frozenset((*source_paths, *all_write_paths, *reviewer_paths))
    if admitted.intersection(forbidden_paths):
        _refuse("FORBIDDEN_PATH_CLAIMED", "a forbidden path is also admitted")
    _validate_no_path_overlap(admitted, context="all admitted paths")
    if changed_paths is not None:
        normalized_changed = {
            _validate_normalized_path(path, context="changed path")
            for path in changed_paths
        }
        unlisted = normalized_changed - admitted
        if unlisted:
            _refuse(
                "UNLISTED_PATH", f"candidate changes unlisted paths {sorted(unlisted)}"
            )
    if record["base_oid"] != base_oid:
        raise AssertionError("validated base OID changed unexpectedly")
    return frozenset(all_write_paths)


def validate_protected_path_ownership(
    record: Mapping[str, Any],
    *,
    claim_paths: Iterable[str],
    expected_repository: str | None = None,
    expected_base_ref: str | None = None,
    expected_base_oid: str | None = None,
    expected_branch: str | None = None,
) -> frozenset[str]:
    """Validate exact, non-overlapping ownership for every protected K0-A path."""

    _require_exact_keys(
        record,
        {
            "schema",
            "status",
            "authority_effect",
            "creates_execution_authority",
            "repository",
            "base_ref",
            "base_oid",
            "branch",
            "protected_paths",
        },
        context="protected path ownership",
    )
    _require_machine_header(record, context="protected path ownership")
    if record["schema"] != OWNERSHIP_SCHEMA:
        _refuse("OWNERSHIP_SCHEMA_INVALID", "unexpected protected ownership schema")
    if record["status"] != "ACTIVE_K0_A_SERIAL_IMPLEMENTATION":
        _refuse(
            "OWNERSHIP_STATUS_INVALID", "protected ownership is not active for K0-A"
        )
    _require_oid(record["base_oid"], context="protected ownership.base_oid")
    for field, expected in (
        ("repository", expected_repository),
        ("base_ref", expected_base_ref),
        ("base_oid", expected_base_oid),
        ("branch", expected_branch),
    ):
        if expected is not None and record[field] != expected:
            _refuse("OWNERSHIP_BINDING_MISMATCH", f"ownership {field} mismatch")

    values = record["protected_paths"]
    if not isinstance(values, list) or not values:
        _refuse("PROTECTED_PATHS_INVALID", "protected_paths must be non-empty")
    paths: list[str] = []
    for index, item in enumerate(values):
        if not isinstance(item, Mapping):
            _refuse(
                "PROTECTED_PATH_INVALID", f"protected path {index} must be an object"
            )
        _require_exact_keys(
            item,
            {
                "path",
                "owner_role",
                "classification",
                "mutation_rule",
                "authority_effect",
                "creates_execution_authority",
            },
            context=f"protected path {index}",
        )
        _require_machine_header(item, context=f"protected path {index}")
        path = _validate_normalized_path(
            item["path"], context=f"protected path {index}.path"
        )
        if not isinstance(item["owner_role"], str) or not item["owner_role"]:
            _refuse("PROTECTED_OWNER_INVALID", f"protected path {path} has no owner")
        if item["classification"] not in {
            "ARCHITECTURE_CONTROL",
            "CLAIM_CONTROL",
            "CONTRACT_CONTROL",
            "OPERATOR_ENTRYPOINT",
            "WITNESS_CONTROL",
        }:
            _refuse(
                "PROTECTED_CLASS_INVALID",
                f"protected path {path} classification invalid",
            )
        if item["mutation_rule"] != "SEPARATE_PR_PRIOR_FLOOR_REVIEW":
            _refuse(
                "PROTECTED_RULE_INVALID", f"protected path {path} mutation rule invalid"
            )
        paths.append(path)
    if paths != _ordinal(paths) or len(paths) != len(set(paths)):
        _refuse(
            "PROTECTED_PATH_ORDER_INVALID", "protected paths must be sorted and unique"
        )
    _validate_no_path_overlap(paths, context="protected paths")
    path_set = frozenset(paths)
    missing = REQUIRED_PROTECTED_PATHS - path_set
    if missing:
        _refuse(
            "PROTECTED_PATH_UNOWNED",
            f"required protected paths are unowned: {sorted(missing)}",
        )
    outside_claim = path_set - frozenset(claim_paths)
    if outside_claim:
        _refuse(
            "PROTECTED_PATH_UNCLAIMED",
            f"protected paths lack write claims: {sorted(outside_claim)}",
        )
    return path_set


def _markdown_registry_rows(text: str) -> dict[str, tuple[str, ...]]:
    rows: dict[str, tuple[str, ...]] = {}
    for line_number, line in enumerate(text.splitlines(), start=1):
        if not line.startswith("|"):
            continue
        cells = tuple(
            cell.strip().strip("`") for cell in line.strip().strip("|").split("|")
        )
        if not cells or cells[0] in {"ID", "---"} or set(cells[0]) <= {"-", ":"}:
            continue
        identifier = cells[0]
        if identifier in rows:
            _refuse(
                "IDENTIFIER_DUPLICATE",
                f"duplicate identifier {identifier} at line {line_number}",
            )
        rows[identifier] = cells
    return rows


def validate_swarm_identifier_registry(
    source: str | Path | bytes | bytearray,
) -> dict[str, tuple[str, ...]]:
    """Validate explicit preservation of laws, aliases, IDs, campaigns, and residuals."""

    raw = _read_source_bytes(source)
    try:
        text = raw.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        _refuse("IDENTIFIER_REGISTRY_NOT_UTF8", str(exc))
    rows = _markdown_registry_rows(text)
    expected = {
        *(f"SWARM-L{number}" for number in range(1, 22)),
        *(f"SAGA-{number:02d}" for number in range(10)),
        *(f"B0.{number}" for number in range(1, 16)),
        *(f"SWARM-001-TEST-{number:03d}" for number in range(1, 67)),
        *(f"SWARM-001-IT-{number:03d}" for number in range(67, 77)),
        *(f"SWARM-001-CAMPAIGN-{number:03d}" for number in range(77, 96)),
        *(f"R-002-{number:02d}" for number in range(1, 9)),
        "SWARM-CAP-075",
        "SWARM-CAP-076",
    }
    for integration in ("SWARM-001-IT-075", "SWARM-001-IT-076"):
        if integration not in rows:
            _refuse(
                "IDENTIFIER_NAMESPACE_COLLAPSE",
                f"integration ID {integration} is absent from its namespace",
            )
    missing = expected - set(rows)
    if missing:
        _refuse("IDENTIFIER_MISSING", f"registry is missing {sorted(missing)}")
    for capability in ("SWARM-CAP-075", "SWARM-CAP-076"):
        if "NOT_IMPLEMENTED" not in rows[capability]:
            _refuse(
                "CAPABILITY_STATUS_INFLATED",
                f"{capability} must remain NOT_IMPLEMENTED",
            )
    return rows


def validate_active_t0_entrypoints(
    repository: str | Path, *, candidate_oid: str = "HEAD"
) -> tuple[str, ...]:
    """Validate the finite T0 surface from exact candidate Git blobs."""

    root = Path(repository).resolve()
    resolved_candidate = _resolve_commit(root, candidate_oid)
    expected = frozenset(ACTIVE_T0_ENTRYPOINTS)
    marked: set[str] = set()
    tree = _run_git(
        root,
        "ls-tree",
        "-r",
        "-z",
        resolved_candidate,
        "--",
        "omega_engine_operads/skills",
        "omega_engine_operads/workflows",
        ACTIVE_T0_ENTRYPOINTS[-1],
    )
    for row in (item for item in tree.split(b"\0") if item):
        if b"\t" not in row:
            _refuse("CANDIDATE_TREE_ENTRY_INVALID", "malformed T0 tree entry")
        metadata, encoded_path = row.split(b"\t", 1)
        path = encoded_path.decode("utf-8", errors="strict")
        _validate_normalized_path(path, context="candidate T0 census path")
        fields = metadata.decode("ascii", errors="strict").split(" ")
        if len(fields) != 3 or fields[1] != "blob":
            continue
        blob = _run_git(root, "cat-file", "blob", fields[2])
        try:
            text = blob.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            _refuse("T0_ENTRYPOINT_NOT_UTF8", f"{path}: {exc}")
        if T0_MARKER in text:
            marked.add(path)
    extra = marked - expected
    if extra:
        _refuse(
            "T0_ENTRYPOINT_UNCLASSIFIED",
            f"unclassified T0 entry points: {sorted(extra)}",
        )
    if marked != expected:
        _refuse(
            "T0_ENTRYPOINT_MISSING",
            f"missing marked T0 entry points: {sorted(expected - marked)}",
        )
    for relative in ACTIVE_T0_ENTRYPOINTS:
        _, blob = _read_candidate_blob(root, resolved_candidate, relative)
        try:
            text = blob.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            _refuse("T0_ENTRYPOINT_NOT_UTF8", f"{relative}: {exc}")
        required = (
            T0_PENDING_STATUS,
            "one repository writer",
            "isolated worktree",
            "explicit pathspec staging",
            "no shared stash",
            "PR-only serial landing",
            "exact-head rereview",
            "preserve foreign dirt",
        )
        missing = [token for token in required if token not in text]
        if missing:
            _refuse("T0_ENTRYPOINT_INCOMPLETE", f"{relative} lacks {missing}")
    _, github_blob = _read_candidate_blob(
        root, resolved_candidate, GITHUB_SKILL_PATH
    )
    github_text = github_blob.decode("utf-8", errors="strict")
    if CANONICAL_LOCAL_CI_IMPLEMENTATION not in github_text:
        _refuse("T0_LOCAL_CI_PATH_STALE", "Git skill lacks canonical local-CI path")
    # Named directly. The ternary this replaces tested whether a module-level
    # constant contained a string that constant literally held, so it was always
    # True and the other branch was unreachable.
    _, review_blob = _read_candidate_blob(
        root, resolved_candidate, REVIEW_SKILL_PATH
    )
    review_text = review_blob.decode("utf-8", errors="strict")
    if CANONICAL_REVIEW_IMPLEMENTATION not in review_text:
        _refuse("T0_REVIEW_PATH_STALE", "review skill lacks canonical review path")
    return ACTIVE_T0_ENTRYPOINTS


def _candidate_changed_paths(
    repository: Path, base_oid: str, candidate_oid: str
) -> set[str]:
    raw = _run_git(
        repository,
        "diff",
        "--no-renames",
        "--name-only",
        "-z",
        "--diff-filter=ACDMRTUXB",
        base_oid,
        candidate_oid,
        "--",
    )
    result: set[str] = set()
    for encoded in raw.split(b"\0"):
        if not encoded:
            continue
        try:
            path = encoded.decode("utf-8", errors="strict")
        except UnicodeDecodeError as exc:
            _refuse("CHANGED_PATH_NOT_UTF8", str(exc))
        result.add(_validate_normalized_path(path, context="candidate changed path"))
    return result


def _working_tree_status(repository: Path) -> tuple[set[str], tuple[str, ...]]:
    """Return untracked paths plus all porcelain rows for exact-locus refusal."""

    raw = _run_git(
        repository, "status", "--porcelain=v1", "-z", "--untracked-files=all"
    )
    untracked: set[str] = set()
    rows: list[str] = []
    for encoded in raw.split(b"\0"):
        if not encoded:
            continue
        row = encoded.decode("utf-8", errors="strict")
        rows.append(row)
        if row.startswith("?? "):
            untracked.add(
                _validate_normalized_path(row[3:], context="untracked candidate path")
            )
    return untracked, tuple(rows)


def _validate_provisional_reconciliation(
    provisional: Mapping[str, Any],
    claims: Mapping[str, Any],
    *,
    canonical_write_paths: frozenset[str],
    expected_repository: str,
    expected_base_ref: str,
    expected_base_oid: str,
    expected_branch: str,
) -> None:
    _require_machine_header(provisional, context="provisional claim")
    if provisional.get("schema") != PROVISIONAL_CLAIM_SCHEMA:
        _refuse("PROVISIONAL_SCHEMA_INVALID", "unexpected provisional claim schema")
    _validate_record_binding(
        provisional,
        context="provisional claim",
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    planning = _validate_unique_paths_any_order(
        provisional.get("planning_write_paths"),
        context="provisional planning_write_paths",
    )
    implementation = _validate_unique_paths_any_order(
        provisional.get("implementation_write_paths"),
        context="provisional implementation_write_paths",
    )
    expected_writes = frozenset((*planning, *implementation))
    if canonical_write_paths != expected_writes:
        _refuse(
            "CLAIM_RECONCILIATION_MISMATCH",
            "canonical writes differ from provisional writes",
        )
    provisional_sources = {
        source.get("path"): str(source.get("sha256", "")).lower()
        for source in provisional.get("source_snapshots", [])
        if isinstance(source, Mapping)
    }
    if provisional_sources != SOURCE_SNAPSHOT_SHA256:
        _refuse("PROVISIONAL_SOURCE_MISMATCH", "provisional source snapshots changed")
    reviewer = _validate_unique_paths_any_order(
        provisional.get("independent_reviewer_owned_paths"),
        context="provisional independent_reviewer_owned_paths",
    )
    if tuple(claims["independent_reviewer_owned_paths"]) != reviewer:
        _refuse(
            "REVIEWER_PATH_MISMATCH", "canonical reviewer paths differ from provisional"
        )


def _require_candidate_document_tokens(
    repository: Path,
    candidate_oid: str,
    path: str,
    tokens: Sequence[str],
    *,
    code: str,
) -> None:
    _, blob = _read_candidate_blob(repository, candidate_oid, path)
    try:
        text = blob.decode("utf-8", errors="strict")
    except UnicodeDecodeError as exc:
        _refuse("DOCUMENT_NOT_UTF8", f"could not decode {path}: {exc}")
    missing = [token for token in tokens if token not in text]
    if missing:
        _refuse(code, f"{path} lacks required tokens {missing}")


def _verify_source_blobs(
    repository: Path, manifest: Mapping[str, Any], candidate_ref: str
) -> dict[str, str]:
    candidate_oid = _resolve_commit(repository, candidate_ref)
    observed: dict[str, str] = {}
    for path, expected in SOURCE_SNAPSHOT_SHA256.items():
        _, blob = _read_candidate_blob(repository, candidate_oid, path)
        actual = hashlib.sha256(blob).hexdigest()
        if actual != expected:
            _refuse("SOURCE_CONTENT_DRIFT", f"exact source bytes changed at {path}")
        observed[path] = actual
    entries = manifest.get("entries", [])
    bound = {
        entry.get("path"): entry.get("sha256")
        for entry in entries
        if isinstance(entry, Mapping)
    }
    if any(bound.get(path) != sha for path, sha in observed.items()):
        _refuse("SOURCE_MANIFEST_MISMATCH", "manifest source hashes differ from blobs")
    return observed


def audit_swarm_k0_a_document_control(
    *,
    repository: str | Path,
    candidate_oid: str,
    expected_repository: str,
    expected_base_ref: str,
    expected_base_oid: str,
    expected_branch: str,
    expected_control_bundle_sha256: str,
    review_mode: str,
    gate_scope: str,
    work_unit: str = WORK_UNIT_PATH,
    claims: str = CLAIM_REGISTRY_PATH,
    ownership: str = OWNERSHIP_PATH,
) -> dict[str, Any]:
    """Run the complete authority-null K0-A document-control audit."""

    scope = _require_gate_scope(gate_scope)
    enforce_t0 = scope == GATE_SCOPE_FULL_K0
    root = Path(repository).resolve()
    _require_sha256(
        expected_control_bundle_sha256,
        context="expected_control_bundle_sha256",
    )
    _validate_repository_object_floor(root)
    _validate_external_bindings(
        root,
        candidate_oid=candidate_oid,
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
        review_mode=review_mode,
    )
    _require_canonical_locator(work_unit, WORK_UNIT_PATH, context="work_unit")
    _require_canonical_locator(claims, CLAIM_REGISTRY_PATH, context="claims")
    _require_canonical_locator(ownership, OWNERSHIP_PATH, context="ownership")

    control_bundle = compute_k0_a_control_bundle(root, candidate_oid=candidate_oid)
    if control_bundle["control_bundle_sha256"] != expected_control_bundle_sha256:
        _refuse(
            "CONTROL_BUNDLE_DIGEST_MISMATCH",
            "candidate control blobs do not match the externally reviewed bundle",
        )

    manifest = _read_candidate_json_object(root, candidate_oid, PLANNING_MANIFEST_PATH)
    _validate_record_binding(
        manifest,
        context="planning manifest",
        expected_repository=expected_repository,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    manifest_report = validate_planning_packet_manifest(
        manifest,
        repository=root,
        candidate_ref=candidate_oid,
        expected_head=candidate_oid,
    )
    claim_record = _read_candidate_json_object(root, candidate_oid, CLAIM_REGISTRY_PATH)
    provisional = _read_candidate_json_object(
        root, candidate_oid, PROVISIONAL_CLAIM_PATH
    )
    ownership_record = _read_candidate_json_object(root, candidate_oid, OWNERSHIP_PATH)
    _validate_record_binding(
        claim_record,
        context="claim registry",
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    _validate_record_binding(
        ownership_record,
        context="protected path ownership",
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    changed_paths = _candidate_changed_paths(root, expected_base_oid, candidate_oid)
    untracked_paths, worktree_status = _working_tree_status(root)
    changed_paths.update(untracked_paths)
    claim_paths = validate_claim_registry(
        claim_record,
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
        changed_paths=changed_paths,
    )
    if worktree_status:
        _refuse(
            "WORKTREE_NOT_CANDIDATE_EXACT",
            f"candidate worktree has {len(worktree_status)} porcelain rows",
        )
    _validate_provisional_reconciliation(
        provisional,
        claim_record,
        canonical_write_paths=claim_paths,
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    protected_paths = validate_protected_path_ownership(
        ownership_record,
        claim_paths=claim_paths,
        expected_repository=expected_repository,
        expected_base_ref=expected_base_ref,
        expected_base_oid=expected_base_oid,
        expected_branch=expected_branch,
    )
    sources = _verify_source_blobs(root, manifest, candidate_oid)
    _require_candidate_document_tokens(
        root,
        candidate_oid,
        ADDENDUM_PATH,
        (
            T0_PENDING_STATUS,
            "ControlStateV1",
            "ExternalEffectProfileV1",
            "CommandEnvelopeV1",
            "EventEnvelopeV1",
            "PolicyEvaluationReceiptV1",
        ),
        code="ADDENDUM_INCOMPLETE",
    )
    _require_candidate_document_tokens(
        root,
        candidate_oid,
        CENSUS_PATH,
        (
            expected_base_oid,
            "REFUSE_UNTIL_WITNESSED",
            "ruleset `20601778`",
            "credential",
            "omega_engine_woland",
            "omega_engine_policy_layer",
        ),
        code="CENSUS_INCOMPLETE",
    )
    _, identifier_blob = _read_candidate_blob(
        root, candidate_oid, IDENTIFIER_REGISTRY_PATH
    )
    identifier_rows = validate_swarm_identifier_registry(identifier_blob)
    if enforce_t0:
        validate_active_t0_entrypoints(root, candidate_oid=candidate_oid)
    return {
        "schema": "omega.swarm.k0_a.document_control_audit.v1",
        "status": "PASS" if enforce_t0 else "PASS_SCOPED_A001",
        "authority_effect": AUTHORITY_EFFECT,
        "creates_execution_authority": CREATES_EXECUTION_AUTHORITY,
        "gate_scope": scope,
        "terminal": enforce_t0,
        "full_k0_admission": enforce_t0,
        "pending_controls": [] if enforce_t0 else [A001_PENDING_CONTROL],
        "repository": expected_repository,
        "candidate_oid": candidate_oid,
        "base_ref": expected_base_ref,
        "base_oid": expected_base_oid,
        "branch": expected_branch,
        "review_mode": review_mode,
        "control_bundle_sha256": expected_control_bundle_sha256,
        "control_bundle_entry_count": len(control_bundle["entries"]),
        "planning_manifest_sha256": manifest_report["aggregate_sha256"],
        "planning_entry_count": manifest_report["entry_count"],
        "changed_path_count": len(changed_paths),
        "claimed_write_path_count": len(claim_paths),
        "protected_path_count": len(protected_paths),
        "source_snapshot_count": len(sources),
        "identifier_count": len(identifier_rows),
        "t0_enforced": enforce_t0,
    }


def _build_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True)
    parser.add_argument("--candidate-oid", required=True)
    parser.add_argument("--expected-repository", required=True)
    parser.add_argument("--expected-base-ref", required=True)
    parser.add_argument("--expected-base-oid", required=True)
    parser.add_argument("--expected-branch", required=True)
    parser.add_argument("--expected-control-bundle-sha256", required=True)
    parser.add_argument("--review-mode", required=True)
    parser.add_argument("--gate-scope", required=True)
    parser.add_argument("--work-unit", required=True)
    parser.add_argument("--claims", required=True)
    parser.add_argument("--ownership", required=True)
    return parser


def _build_source_parser() -> argparse.ArgumentParser:
    parser = argparse.ArgumentParser(description="verify exact K0-A source blobs")
    parser.add_argument("--repository", required=True)
    parser.add_argument("--candidate-oid", required=True)
    parser.add_argument("--expected-repository", required=True)
    parser.add_argument("--expected-base-ref", required=True)
    parser.add_argument("--expected-base-oid", required=True)
    parser.add_argument("--expected-branch", required=True)
    parser.add_argument("--expected-control-bundle-sha256", required=True)
    parser.add_argument("--review-mode", required=True)
    parser.add_argument("--work-unit", required=True)
    return parser


def main(argv: Sequence[str] | None = None) -> int:
    """CLI entry point.  Diagnostics remain authority-null."""

    arguments = list(sys.argv[1:] if argv is None else argv)
    try:
        if arguments and arguments[0] == "verify-source-blobs":
            namespace = _build_source_parser().parse_args(arguments[1:])
            root = Path(namespace.repository).resolve()
            _validate_repository_object_floor(root)
            _require_canonical_locator(
                namespace.work_unit, WORK_UNIT_PATH, context="work_unit"
            )
            _require_sha256(
                namespace.expected_control_bundle_sha256,
                context="expected_control_bundle_sha256",
            )
            _validate_external_bindings(
                root,
                candidate_oid=namespace.candidate_oid,
                expected_repository=namespace.expected_repository,
                expected_base_ref=namespace.expected_base_ref,
                expected_base_oid=namespace.expected_base_oid,
                expected_branch=namespace.expected_branch,
                review_mode=namespace.review_mode,
            )
            control_bundle = compute_k0_a_control_bundle(
                root, candidate_oid=namespace.candidate_oid
            )
            if (
                control_bundle["control_bundle_sha256"]
                != namespace.expected_control_bundle_sha256
            ):
                _refuse(
                    "CONTROL_BUNDLE_DIGEST_MISMATCH",
                    "candidate control blobs do not match the externally reviewed bundle",
                )
            manifest = _read_candidate_json_object(
                root, namespace.candidate_oid, PLANNING_MANIFEST_PATH
            )
            _validate_record_binding(
                manifest,
                context="planning manifest",
                expected_repository=namespace.expected_repository,
                expected_base_oid=namespace.expected_base_oid,
                expected_branch=namespace.expected_branch,
            )
            observed = _verify_source_blobs(root, manifest, namespace.candidate_oid)
            print(
                "PASS authority_effect=null creates_execution_authority=false "
                f"source_snapshot_count={len(observed)}"
            )
            return 0

        namespace = _build_parser().parse_args(arguments)
        report = audit_swarm_k0_a_document_control(
            repository=namespace.repository,
            candidate_oid=namespace.candidate_oid,
            expected_repository=namespace.expected_repository,
            expected_base_ref=namespace.expected_base_ref,
            expected_base_oid=namespace.expected_base_oid,
            expected_branch=namespace.expected_branch,
            expected_control_bundle_sha256=(namespace.expected_control_bundle_sha256),
            review_mode=namespace.review_mode,
            gate_scope=namespace.gate_scope,
            work_unit=namespace.work_unit,
            claims=namespace.claims,
            ownership=namespace.ownership,
        )
        print(json.dumps(report, sort_keys=True, separators=(",", ":")))
        return 0
    except DocumentControlError as exc:
        print(f"REFUSE {exc}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    raise SystemExit(main())
