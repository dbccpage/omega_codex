"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import json
import os
import tempfile
from pathlib import Path
from typing import Any

from .domain import (
    ACTIVE_PATH_MAP_PATH,
    CONTRACT_PATH,
    DOC_ROOT,
    EXEMPTIONS_PATH,
    IntegrityError,
    get_documentation_paths,
    is_document_relative_path,
)

# ==============================================================================
# Configuration Constants (section candidate: "configuration_cnstants")
# ==============================================================================

MAX_CONTROL_BYTES = 16 * 1024 * 1024

DEFAULT_ENCODING = "utf-8"
FILE_MODE_WRITE = "w"
NEWLINE = "\n"
PATH_SEPARATOR = "/"
TEMP_FILE_PREFIX = "."
JOIN_DELIMITER = ", "

# Documentation contract specification keys
KEY_SCHEMA_VERSION = "schema_version"
KEY_DOCUMENTATION_ROOT = "documentation_root"
KEY_SOURCE_ROOTS = "source_roots"
KEY_GENERATED_CONTROL_ARTIFACTS = "generated_control_artifacts"
KEY_RAW_ARCHIVE_PREFIX = "raw_archive_prefix"
KEY_EDUCATION_COPY_SETS = "education_copy_sets"
KEY_CANONICAL_FRONTMATTER = "canonical_frontmatter"
KEY_ALLOWED_DISPOSITIONS = "allowed_dispositions"
KEY_ALLOWED_CLAIM_STATUSES = "allowed_claim_statuses"
KEY_SOURCE_DRIFT_ROOTS = "source_drift_roots"
KEY_TEXT_EXTENSIONS = "text_extensions"

REQUIRED_CONTRACT_KEYS: frozenset[str] = frozenset({
    KEY_SCHEMA_VERSION,
    KEY_DOCUMENTATION_ROOT,
    KEY_SOURCE_ROOTS,
    KEY_GENERATED_CONTROL_ARTIFACTS,
    KEY_RAW_ARCHIVE_PREFIX,
    KEY_EDUCATION_COPY_SETS,
    KEY_CANONICAL_FRONTMATTER,
    KEY_ALLOWED_DISPOSITIONS,
    KEY_ALLOWED_CLAIM_STATUSES,
    KEY_SOURCE_DRIFT_ROOTS,
    KEY_TEXT_EXTENSIONS,
})

# Source exemptions document keys
KEY_EXEMPTIONS = "exemptions"
KEY_REASON = "reason"

# Active path map keys
KEY_ROUTES = "routes"
KEY_FROM = "from"
KEY_TO = "to"

# Archive record keys and path segments
DIR_ARCHIVE = "archive"
DIR_RECORDS = "records"
FILENAME_MANIFEST = "manifest.jsonl"
KEY_RAW_PATH = "raw_path"
KEY_RECORD_PATH = "record_path"

# Static error message templates
ERR_EXEMPTIONS_OBJECT_REQUIRED = "source-exemptions.json must contain an object named exemptions"
ERR_EXEMPTION_MUST_MAP_OBJECT = "Each source exemption must map a source path to an object"
ERR_ROUTES_LIST_REQUIRED = "active-path-map.json must contain a routes list"

# Configuration constants lookup table for YAML mapping ("configuration_cnstants")
CONFIGURATION_CONSTANTS: dict[str, Any] = {
    "max_control_bytes": MAX_CONTROL_BYTES,
    "default_encoding": DEFAULT_ENCODING,
    "file_mode_write": FILE_MODE_WRITE,
    "newline": NEWLINE,
    "path_separator": PATH_SEPARATOR,
    "temp_file_prefix": TEMP_FILE_PREFIX,
    "join_delimiter": JOIN_DELIMITER,
    "key_schema_version": KEY_SCHEMA_VERSION,
    "key_documentation_root": KEY_DOCUMENTATION_ROOT,
    "key_source_roots": KEY_SOURCE_ROOTS,
    "key_generated_control_artifacts": KEY_GENERATED_CONTROL_ARTIFACTS,
    "key_raw_archive_prefix": KEY_RAW_ARCHIVE_PREFIX,
    "key_education_copy_sets": KEY_EDUCATION_COPY_SETS,
    "key_canonical_frontmatter": KEY_CANONICAL_FRONTMATTER,
    "key_allowed_dispositions": KEY_ALLOWED_DISPOSITIONS,
    "key_allowed_claim_statuses": KEY_ALLOWED_CLAIM_STATUSES,
    "key_source_drift_roots": KEY_SOURCE_DRIFT_ROOTS,
    "key_text_extensions": KEY_TEXT_EXTENSIONS,
    "required_contract_keys": sorted(REQUIRED_CONTRACT_KEYS),
    "key_exemptions": KEY_EXEMPTIONS,
    "key_reason": KEY_REASON,
    "key_routes": KEY_ROUTES,
    "key_from": KEY_FROM,
    "key_to": KEY_TO,
    "dir_archive": DIR_ARCHIVE,
    "dir_records": DIR_RECORDS,
    "filename_manifest": FILENAME_MANIFEST,
    "key_raw_path": KEY_RAW_PATH,
    "key_record_path": KEY_RECORD_PATH,
    "err_exemptions_object_required": ERR_EXEMPTIONS_OBJECT_REQUIRED,
    "err_exemption_must_map_object": ERR_EXEMPTION_MUST_MAP_OBJECT,
    "err_routes_list_required": ERR_ROUTES_LIST_REQUIRED,
}
CONFIGURATION_CNSTANTS = CONFIGURATION_CONSTANTS


def load_json(path: Path) -> dict[str, Any]:
    try:
        if path.stat().st_size > MAX_CONTROL_BYTES:
            raise IntegrityError(f"JSON control file exceeds {MAX_CONTROL_BYTES} bytes: {path}")
        value = json.loads(path.read_text(encoding=DEFAULT_ENCODING))
    except (OSError, json.JSONDecodeError) as error:
        raise IntegrityError(f"Cannot read JSON {path}: {error}") from error
    if not isinstance(value, dict):
        raise IntegrityError(f"JSON object required in {path}")
    return value


def load_contract(path: Path | None = None, repo_root: Path | None = None) -> dict[str, Any]:
    if path is None:
        path = get_documentation_paths(repo_root).contract_path if repo_root is not None else CONTRACT_PATH
    contract = load_json(path)
    missing = sorted(REQUIRED_CONTRACT_KEYS - set(contract))
    if missing:
        raise IntegrityError(f"Documentation contract is missing: {JOIN_DELIMITER.join(missing)}")
    return contract


def load_exemptions(path: Path | None = None, repo_root: Path | None = None) -> dict[str, dict[str, Any]]:
    if path is None:
        path = get_documentation_paths(repo_root).exemptions_path if repo_root is not None else EXEMPTIONS_PATH
    if not path.exists():
        return {}
    document = load_json(path)
    exemptions = document.get(KEY_EXEMPTIONS, {})
    if not isinstance(exemptions, dict):
        raise IntegrityError(ERR_EXEMPTIONS_OBJECT_REQUIRED)
    normalized: dict[str, dict[str, Any]] = {}
    for entry_path, value in exemptions.items():
        if not isinstance(entry_path, str) or not isinstance(value, dict):
            raise IntegrityError(ERR_EXEMPTION_MUST_MAP_OBJECT)
        reason = value.get(KEY_REASON)
        if not isinstance(reason, str) or not reason.strip():
            raise IntegrityError(f"Source exemption for {entry_path} requires a non-empty {KEY_REASON}")
        normalized[entry_path] = value
    return normalized


def active_route_destinations(path: Path | None = None, repo_root: Path | None = None) -> dict[str, str]:
    """Load moved active routes so deleted legacy paths retain a real destination."""
    if path is None:
        path = get_documentation_paths(repo_root).active_path_map_path if repo_root is not None else ACTIVE_PATH_MAP_PATH
    if not path.exists():
        return {}
    document = load_json(path)
    routes = document.get(KEY_ROUTES)
    if not isinstance(routes, list):
        raise IntegrityError(ERR_ROUTES_LIST_REQUIRED)
    destinations: dict[str, str] = {}
    for number, route in enumerate(routes, start=1):
        if not isinstance(route, dict):
            raise IntegrityError(f"active-path-map.json route {number} is not an object")
        source = route.get(KEY_FROM)
        destination = route.get(KEY_TO)
        if not isinstance(source, str) or not is_document_relative_path(source):
            raise IntegrityError(f"active-path-map.json route {number} has an unsafe {KEY_FROM} path")
        if not isinstance(destination, str) or not is_document_relative_path(destination):
            raise IntegrityError(f"active-path-map.json route {number} has an unsafe {KEY_TO} path")
        previous = destinations.setdefault(source, destination)
        if previous != destination:
            raise IntegrityError(f"active-path-map.json maps {source} to more than one destination")
    return destinations


def archive_record_destinations(
    contract: dict[str, Any], manifest_path: Path | None = None, repo_root: Path | None = None
) -> dict[str, str]:
    """Read the archive builder's raw-to-record map when the rewrite estate exists."""
    if manifest_path is None:
        manifest_path = (
            get_documentation_paths(repo_root).archive_manifest_path
            if repo_root is not None
            else DOC_ROOT / DIR_ARCHIVE / DIR_RECORDS / FILENAME_MANIFEST
        )
    if not manifest_path.exists():
        return {}
    documentation_root = contract[KEY_DOCUMENTATION_ROOT].rstrip(PATH_SEPARATOR)
    destinations: dict[str, str] = {}
    try:
        lines = manifest_path.read_text(encoding=DEFAULT_ENCODING).splitlines()
    except OSError as error:
        raise IntegrityError(f"Cannot read archive record manifest {manifest_path}: {error}") from error
    for number, line in enumerate(lines, start=1):
        if not line.strip():
            continue
        try:
            record = json.loads(line)
        except json.JSONDecodeError as error:
            raise IntegrityError(
                f"Invalid archive record manifest line {number}: {error}"
            ) from error
        raw_path = record.get(KEY_RAW_PATH) if isinstance(record, dict) else None
        record_path = record.get(KEY_RECORD_PATH) if isinstance(record, dict) else None
        if not isinstance(raw_path, str) or not isinstance(record_path, str):
            raise IntegrityError(
                f"Archive record manifest line {number} lacks {KEY_RAW_PATH} or {KEY_RECORD_PATH}"
            )
        absolute_raw_path = f"{documentation_root}{PATH_SEPARATOR}{raw_path.lstrip(PATH_SEPARATOR)}"
        if absolute_raw_path in destinations and destinations[absolute_raw_path] != record_path:
            raise IntegrityError(f"Archive record manifest maps {raw_path} more than once")
        destinations[absolute_raw_path] = record_path
    return destinations


def write_text_atomic(path: Path, text: str) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    descriptor, temporary_name = tempfile.mkstemp(
        prefix=f"{TEMP_FILE_PREFIX}{path.name}{TEMP_FILE_PREFIX}",
        dir=path.parent,
    )
    temporary = Path(temporary_name)
    try:
        with os.fdopen(descriptor, FILE_MODE_WRITE, encoding=DEFAULT_ENCODING, newline=NEWLINE) as handle:
            handle.write(text)
            handle.flush()
            os.fsync(handle.fileno())
        os.replace(temporary, path)
    except Exception:
        temporary.unlink(missing_ok=True)
        raise


def write_json_atomic(path: Path, value: Any) -> None:
    write_text_atomic(path, json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + NEWLINE)


def read_jsonl(path: Path) -> list[dict[str, Any]]:
    try:
        lines = path.read_text(encoding=DEFAULT_ENCODING).splitlines()
    except OSError as error:
        raise IntegrityError(f"Cannot read ledger {path}: {error}") from error
    rows: list[dict[str, Any]] = []
    for number, line in enumerate(lines, start=1):
        if not line.strip():
            continue
        try:
            value = json.loads(line)
        except json.JSONDecodeError as error:
            raise IntegrityError(f"Invalid JSONL in {path}:{number}: {error}") from error
        if not isinstance(value, dict):
            raise IntegrityError(f"Ledger row {number} is not an object")
        rows.append(value)
    return rows
