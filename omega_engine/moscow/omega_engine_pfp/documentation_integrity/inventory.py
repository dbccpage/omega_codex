"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import argparse
import json
from dataclasses import dataclass
from pathlib import Path
from typing import Any, Iterable

from .configuration import (
    active_route_destinations,
    archive_record_destinations,
    load_exemptions,
    load_json,
    write_json_atomic,
    write_text_atomic,
)
from .domain import (
    ARCHIVE_LOCK_PATH,
    EDUCATION_LOCK_PATH,
    LEDGER_PATH,
    MIGRATION_MAP_PATH,
    DocumentationPaths,
    IntegrityError,
    absolute_repo_path,
    extension_kind,
    get_documentation_paths,
    is_control_artifact,
    root_for_path,
)
from .git_adapter import git_index_blobs, git_revision, git_tracked_paths
from .source_classification import (
    CLASSIFICATION_CONSTANTS,
    ClassificationContext,
    SourceClassifier,
    classify_source,
)
from .source_discovery import (
    DISCOVERY_CONSTANTS,
    SourceDiscovery,
    git_discovered_paths,
    hash_stable_paths,
    sha256_file,
    sha256_file_with_size,
)

# ==============================================================================
# Inventory Constants (review table: INVENTORY_CONSTANTS)
# ==============================================================================

SCHEMA_SOURCE_LEDGER_V1 = "symbol-game-source-ledger/v1"
SCHEMA_MIGRATION_MAP_V1 = "symbol-game-migration-map/v1"
SCHEMA_RAW_ARCHIVE_LOCK_V1 = "symbol-game-raw-archive-lock/v1"
SCHEMA_EDUCATION_COPY_LOCK_V1 = "symbol-game-education-copy-lock/v1"

FIELD_SCHEMA_VERSION = "schema_version"
FIELD_SOURCE_PATH = "source_path"
FIELD_SOURCE_ROOT = "source_root"
FIELD_SOURCE_REVISION = "source_revision"
FIELD_AUTHORITY_EFFECT = "authority_effect"
FIELD_REVIEW_STATE = "review_state"
FIELD_ENTRY_TYPE = "entry_type"
FIELD_CONTENT_TYPE = "content_type"
FIELD_SOURCE_SHA256 = "source_sha256"
FIELD_HASH_STATUS = "hash_status"
FIELD_SIZE_BYTES = "size_bytes"
FIELD_GIT_STATE = "git_state"
FIELD_GIT_BLOB = "git_blob"
FIELD_ENTRIES = "entries"
FIELD_ALGORITHM = "algorithm"
FIELD_RAW_ARCHIVE_PREFIX = "raw_archive_prefix"
FIELD_DOCUMENTATION_STAGE = "documentation_stage"
FIELD_MAPPINGS = "mappings"
FIELD_DESTINATION_DOCS = "destination_docs"
FIELD_MAPPING_STATUS = "mapping_status"
FIELD_CLAIM_STATUS = "claim_status"
FIELD_EXEMPTION_REASON = "exemption_reason"
FIELD_COPY_SET = "copy_set"
FIELD_DESTINATION_PATH = "destination_path"
FIELD_DESTINATION_SHA256 = "destination_sha256"
FIELD_COPY_STATUS = "copy_status"

VALUE_AUTHORITY_EFFECT_NONE = "None"
VALUE_REVIEW_STATE_INVENTORY = "inventory"
VALUE_ENTRY_TYPE_FILE = "file"
VALUE_ENTRY_TYPE_GENERATED_DIR = "generated_directory"
VALUE_ENTRY_TYPE_INACCESSIBLE_DIR = "inaccessible_directory"
VALUE_CONTENT_TYPE_UNAVAILABLE = "unavailable"
VALUE_CONTENT_TYPE_DIRECTORY = "directory"
VALUE_HASH_STATUS_NOT_HASHED = "not_hashed_transient"
VALUE_HASH_STATUS_SHA256 = "sha256"
VALUE_HASH_STATUS_UNAVAILABLE = "unavailable"
VALUE_STATE_IGNORED = "ignored"
VALUE_STATE_ACCESS_BLOCKED = "access_blocked"
VALUE_STATE_TRACKED = "tracked"
VALUE_STATE_UNTRACKED = "untracked"
VALUE_STAGE_FOUNDATION = "foundation"
VALUE_ALGORITHM_SHA256 = "sha256"
VALUE_COPY_VERIFIED = "verified"
VALUE_COPY_MISMATCH = "mismatch"
VALUE_COPY_PENDING = "pending_copy"

LABEL_RAW_ARCHIVE = "Raw archive"
LABEL_EDUCATION_SOURCE = "Education source"

CHAR_SLASH = "/"
NEWLINE = "\n"

ERR_MUST_CONTAIN_ENTRIES = "{path} must contain an entries list"
ERR_LOCK_STABILITY_CHANGED = (
    "{label} lock would change ({preview}). Use the explicit refresh flag only for an approved source change."
)

MAPPING_ENTRY_KEYS = (
    FIELD_SOURCE_PATH,
    FIELD_SOURCE_ROOT,
    FIELD_DESTINATION_DOCS,
    FIELD_MAPPING_STATUS,
    FIELD_CLAIM_STATUS,
    FIELD_AUTHORITY_EFFECT,
    FIELD_EXEMPTION_REASON,
)

INVENTORY_CONSTANTS: dict[str, Any] = {
    "schema_source_ledger_v1": SCHEMA_SOURCE_LEDGER_V1,
    "schema_migration_map_v1": SCHEMA_MIGRATION_MAP_V1,
    "schema_raw_archive_lock_v1": SCHEMA_RAW_ARCHIVE_LOCK_V1,
    "schema_education_copy_lock_v1": SCHEMA_EDUCATION_COPY_LOCK_V1,
    "field_schema_version": FIELD_SCHEMA_VERSION,
    "field_source_path": FIELD_SOURCE_PATH,
    "field_source_root": FIELD_SOURCE_ROOT,
    "field_source_revision": FIELD_SOURCE_REVISION,
    "field_authority_effect": FIELD_AUTHORITY_EFFECT,
    "field_review_state": FIELD_REVIEW_STATE,
    "field_entry_type": FIELD_ENTRY_TYPE,
    "field_content_type": FIELD_CONTENT_TYPE,
    "field_source_sha256": FIELD_SOURCE_SHA256,
    "field_hash_status": FIELD_HASH_STATUS,
    "field_size_bytes": FIELD_SIZE_BYTES,
    "field_git_state": FIELD_GIT_STATE,
    "field_git_blob": FIELD_GIT_BLOB,
    "field_entries": FIELD_ENTRIES,
    "field_algorithm": FIELD_ALGORITHM,
    "field_raw_archive_prefix": FIELD_RAW_ARCHIVE_PREFIX,
    "field_documentation_stage": FIELD_DOCUMENTATION_STAGE,
    "field_mappings": FIELD_MAPPINGS,
    "field_destination_docs": FIELD_DESTINATION_DOCS,
    "field_mapping_status": FIELD_MAPPING_STATUS,
    "field_claim_status": FIELD_CLAIM_STATUS,
    "field_exemption_reason": FIELD_EXEMPTION_REASON,
    "field_copy_set": FIELD_COPY_SET,
    "field_destination_path": FIELD_DESTINATION_PATH,
    "field_destination_sha256": FIELD_DESTINATION_SHA256,
    "field_copy_status": FIELD_COPY_STATUS,
    "value_authority_effect_none": VALUE_AUTHORITY_EFFECT_NONE,
    "value_review_state_inventory": VALUE_REVIEW_STATE_INVENTORY,
    "value_entry_type_file": VALUE_ENTRY_TYPE_FILE,
    "value_entry_type_generated_dir": VALUE_ENTRY_TYPE_GENERATED_DIR,
    "value_entry_type_inaccessible_dir": VALUE_ENTRY_TYPE_INACCESSIBLE_DIR,
    "value_content_type_unavailable": VALUE_CONTENT_TYPE_UNAVAILABLE,
    "value_content_type_directory": VALUE_CONTENT_TYPE_DIRECTORY,
    "value_hash_status_not_hashed": VALUE_HASH_STATUS_NOT_HASHED,
    "value_hash_status_sha256": VALUE_HASH_STATUS_SHA256,
    "value_hash_status_unavailable": VALUE_HASH_STATUS_UNAVAILABLE,
    "value_state_ignored": VALUE_STATE_IGNORED,
    "value_state_access_blocked": VALUE_STATE_ACCESS_BLOCKED,
    "value_state_tracked": VALUE_STATE_TRACKED,
    "value_state_untracked": VALUE_STATE_UNTRACKED,
    "value_stage_foundation": VALUE_STAGE_FOUNDATION,
    "value_algorithm_sha256": VALUE_ALGORITHM_SHA256,
    "value_copy_verified": VALUE_COPY_VERIFIED,
    "value_copy_mismatch": VALUE_COPY_MISMATCH,
    "value_copy_pending": VALUE_COPY_PENDING,
    "label_raw_archive": LABEL_RAW_ARCHIVE,
    "label_education_source": LABEL_EDUCATION_SOURCE,
    "err_must_contain_entries": ERR_MUST_CONTAIN_ENTRIES,
    "err_lock_stability_changed": ERR_LOCK_STABILITY_CHANGED,
}


# ==============================================================================
# Inventory Context & Manager
# ==============================================================================


@dataclass(frozen=True, slots=True)
class InventoryContext:
    repo_root: Path
    contract: dict[str, Any]
    exemptions: dict[str, dict[str, Any]]
    archive_destinations: dict[str, str]
    active_routes: dict[str, str]
    blobs: dict[str, str]
    revision: str

    def classify(self, path: str, root: dict[str, Any], state: str, kind: str) -> dict[str, Any]:
        return classify_source(
            ClassificationContext(
                self.contract,
                self.exemptions,
                self.archive_destinations,
                self.active_routes,
                path,
                root,
                state,
                kind,
            )
        )


@dataclass(frozen=True, slots=True)
class LockPolicy:
    existing_path: Path
    refresh: bool
    label: str
    source_field: str = FIELD_SOURCE_PATH
    hash_field: str = FIELD_SOURCE_SHA256


class InventoryManager:
    """Collects and writes documentation inventory, ledger, and lock manifests."""

    def _base_row(self, context: InventoryContext, path: str, root: dict[str, Any]) -> dict[str, Any]:
        return {
            FIELD_SCHEMA_VERSION: SCHEMA_SOURCE_LEDGER_V1,
            FIELD_SOURCE_PATH: path,
            FIELD_SOURCE_ROOT: root["id"],
            FIELD_SOURCE_REVISION: context.revision,
            FIELD_AUTHORITY_EFFECT: VALUE_AUTHORITY_EFFECT_NONE,
            FIELD_REVIEW_STATE: VALUE_REVIEW_STATE_INVENTORY,
        }

    def _file_row(
        self,
        context: InventoryContext,
        source_path: str,
        git_state: str,
        stable_hash: tuple[str | None, int | None],
    ) -> dict[str, Any]:
        root = root_for_path(context.contract, source_path)
        source_hash, size = stable_hash
        if git_state == VALUE_STATE_IGNORED:
            source_hash = None
            size = absolute_repo_path(context.repo_root, source_path).stat().st_size
        elif source_hash is None:
            git_state = VALUE_STATE_ACCESS_BLOCKED
        row = self._base_row(context, source_path, root)
        row.update(
            entry_type=VALUE_ENTRY_TYPE_FILE,
            content_type=extension_kind(source_path),
            source_sha256=source_hash,
            hash_status=(
                VALUE_HASH_STATUS_NOT_HASHED
                if git_state == VALUE_STATE_IGNORED
                else VALUE_HASH_STATUS_SHA256
                if source_hash
                else VALUE_HASH_STATUS_UNAVAILABLE
            ),
            size_bytes=size,
            git_state=git_state,
            git_blob=context.blobs.get(source_path),
        )
        row.update(context.classify(source_path, root, git_state, VALUE_ENTRY_TYPE_FILE))
        return row

    def _directory_row(
        self, context: InventoryContext, pseudo_path: str, state: str, entry_type: str
    ) -> dict[str, Any] | None:
        path = pseudo_path.rstrip(CHAR_SLASH)
        if is_control_artifact(context.contract, path):
            return None
        try:
            root = root_for_path(context.contract, path)
        except IntegrityError:
            return None
        row = self._base_row(context, pseudo_path, root)
        inaccessible = entry_type == VALUE_ENTRY_TYPE_INACCESSIBLE_DIR
        row.update(
            entry_type=entry_type,
            content_type=VALUE_CONTENT_TYPE_UNAVAILABLE if inaccessible else VALUE_CONTENT_TYPE_DIRECTORY,
            source_sha256=None,
            hash_status=VALUE_HASH_STATUS_UNAVAILABLE if inaccessible else VALUE_HASH_STATUS_NOT_HASHED,
            size_bytes=None,
            git_state=state,
            git_blob=None,
        )
        row.update(context.classify(path, root, state, entry_type))
        return row

    def collect_inventory(
        self, repo_root: Path, contract: dict[str, Any], paths: DocumentationPaths | None = None
    ) -> list[dict[str, Any]]:
        doc_paths = paths or get_documentation_paths(repo_root)
        tracked = git_tracked_paths(repo_root, contract)
        files, directories, inaccessible = git_discovered_paths(repo_root, contract)
        expected = (tracked | set(files)) - set(contract["generated_control_artifacts"])
        ignored = {path for path, state in files.items() if state == VALUE_STATE_IGNORED}
        hashes = hash_stable_paths(repo_root, (path for path in expected if path not in ignored))
        context = InventoryContext(
            repo_root,
            contract,
            load_exemptions(path=doc_paths.exemptions_path),
            archive_record_destinations(contract, manifest_path=doc_paths.archive_manifest_path),
            active_route_destinations(path=doc_paths.active_path_map_path),
            git_index_blobs(repo_root, contract),
            git_revision(repo_root),
        )
        rows: list[dict[str, Any]] = []
        for path in sorted(expected):
            state = files.get(path, VALUE_STATE_TRACKED if path in tracked else VALUE_STATE_UNTRACKED)
            try:
                stable_hash = hashes.get(path, (None, None))
                rows.append(self._file_row(context, path, state, stable_hash))
            except OSError:
                rows.append(self._file_row(context, path, VALUE_STATE_ACCESS_BLOCKED, (None, None)))
        for path, state in sorted(directories.items()):
            if row := self._directory_row(context, path, state, VALUE_ENTRY_TYPE_GENERATED_DIR):
                rows.append(row)
        for path in sorted(inaccessible):
            if row := self._directory_row(context, path, VALUE_STATE_ACCESS_BLOCKED, VALUE_ENTRY_TYPE_INACCESSIBLE_DIR):
                rows.append(row)
        return sorted(rows, key=lambda row: row[FIELD_SOURCE_PATH])

    def archive_entries(
        self, rows: Iterable[dict[str, Any]], contract: dict[str, Any]
    ) -> list[dict[str, Any]]:
        prefix = contract["raw_archive_prefix"].rstrip(CHAR_SLASH) + CHAR_SLASH
        return [
            {
                FIELD_SOURCE_PATH: row[FIELD_SOURCE_PATH],
                FIELD_SOURCE_SHA256: row[FIELD_SOURCE_SHA256],
                FIELD_SIZE_BYTES: row[FIELD_SIZE_BYTES],
            }
            for row in rows
            if row[FIELD_SOURCE_PATH].startswith(prefix) and row[FIELD_ENTRY_TYPE] == VALUE_ENTRY_TYPE_FILE
        ]

    def education_entries(
        self, rows: Iterable[dict[str, Any]], repo_root: Path, contract: dict[str, Any]
    ) -> list[dict[str, Any]]:
        entries: list[dict[str, Any]] = []
        for copy_set in contract["education_copy_sets"]:
            source_prefix = copy_set["source_prefix"].rstrip(CHAR_SLASH) + CHAR_SLASH
            destination_prefix = copy_set["destination_prefix"].rstrip(CHAR_SLASH) + CHAR_SLASH
            for row in rows:
                source_path = row[FIELD_SOURCE_PATH]
                if (
                    row[FIELD_ENTRY_TYPE] != VALUE_ENTRY_TYPE_FILE
                    or row[FIELD_HASH_STATUS] != VALUE_HASH_STATUS_SHA256
                    or not source_path.startswith(source_prefix)
                ):
                    continue
                suffix = source_path[len(source_prefix) :]
                destination_path = destination_prefix + suffix
                target = absolute_repo_path(repo_root, destination_path)
                if target.exists() and target.is_file():
                    destination_hash = sha256_file(target)
                    copy_status = VALUE_COPY_VERIFIED if destination_hash == row[FIELD_SOURCE_SHA256] else VALUE_COPY_MISMATCH
                else:
                    destination_hash = None
                    copy_status = VALUE_COPY_PENDING
                entries.append(
                    {
                        FIELD_COPY_SET: copy_set["id"],
                        FIELD_SOURCE_PATH: source_path,
                        FIELD_SOURCE_SHA256: row[FIELD_SOURCE_SHA256],
                        FIELD_DESTINATION_PATH: destination_path,
                        FIELD_DESTINATION_SHA256: destination_hash,
                        FIELD_COPY_STATUS: copy_status,
                    }
                )
        return sorted(entries, key=lambda entry: entry[FIELD_SOURCE_PATH])

    def require_lock_stability(self, policy: LockPolicy, current_entries: list[dict[str, Any]]) -> None:
        if not policy.existing_path.exists() or policy.refresh:
            return
        old_document = load_json(policy.existing_path)
        old_entries = old_document.get(FIELD_ENTRIES, [])
        if not isinstance(old_entries, list):
            raise IntegrityError(ERR_MUST_CONTAIN_ENTRIES.format(path=policy.existing_path))
        old_map = {
            entry[policy.source_field]: entry.get(policy.hash_field)
            for entry in old_entries
            if isinstance(entry, dict)
        }
        new_map = {
            entry[policy.source_field]: entry.get(policy.hash_field) for entry in current_entries
        }
        if old_map != new_map:
            changed = sorted(set(old_map) ^ set(new_map))
            changed.extend(
                path for path in set(old_map) & set(new_map) if old_map[path] != new_map[path]
            )
            preview = ", ".join(sorted(set(changed))[:5])
            raise IntegrityError(
                ERR_LOCK_STABILITY_CHANGED.format(label=policy.label, preview=preview)
            )

    def _mapping_entries(self, rows: list[dict[str, Any]]) -> list[dict[str, Any]]:
        return [{key: row[key] for key in MAPPING_ENTRY_KEYS} for row in rows]

    def _write_inventory_documents(
        self,
        repo_root: Path,
        contract: dict[str, Any],
        rows: list[dict[str, Any]],
        archive: list[dict[str, Any]],
        education: list[dict[str, Any]],
        paths: DocumentationPaths | None = None,
    ) -> None:
        doc_paths = paths or get_documentation_paths(repo_root)
        revision = git_revision(repo_root)
        write_text_atomic(
            doc_paths.ledger_path,
            "".join(
                json.dumps(row, ensure_ascii=False, sort_keys=True, separators=(",", ":")) + NEWLINE
                for row in rows
            ),
        )
        write_json_atomic(
            doc_paths.migration_map_path,
            {
                FIELD_SCHEMA_VERSION: SCHEMA_MIGRATION_MAP_V1,
                FIELD_DOCUMENTATION_STAGE: contract.get(FIELD_DOCUMENTATION_STAGE, VALUE_STAGE_FOUNDATION),
                FIELD_SOURCE_REVISION: revision,
                FIELD_MAPPINGS: self._mapping_entries(rows),
            },
        )
        write_json_atomic(
            doc_paths.archive_lock_path,
            {
                FIELD_SCHEMA_VERSION: SCHEMA_RAW_ARCHIVE_LOCK_V1,
                FIELD_ALGORITHM: VALUE_ALGORITHM_SHA256,
                FIELD_RAW_ARCHIVE_PREFIX: contract["raw_archive_prefix"],
                FIELD_SOURCE_REVISION: revision,
                FIELD_ENTRIES: archive,
            },
        )
        write_json_atomic(
            doc_paths.education_lock_path,
            {
                FIELD_SCHEMA_VERSION: SCHEMA_EDUCATION_COPY_LOCK_V1,
                FIELD_ALGORITHM: VALUE_ALGORITHM_SHA256,
                FIELD_SOURCE_REVISION: revision,
                FIELD_ENTRIES: education,
            },
        )

    def write_inventory(
        self,
        repo_root: Path,
        contract: dict[str, Any],
        args: Any,
        paths: DocumentationPaths | None = None,
    ) -> list[dict[str, Any]]:
        doc_paths = paths or get_documentation_paths(repo_root)
        rows = self.collect_inventory(repo_root, contract, paths=doc_paths)
        archive = self.archive_entries(rows, contract)
        education = self.education_entries(rows, repo_root, contract)
        refresh_archive = getattr(args, "refresh_archive_lock", False)
        refresh_education = getattr(args, "refresh_education_lock", False)
        self.require_lock_stability(
            LockPolicy(doc_paths.archive_lock_path, refresh_archive, LABEL_RAW_ARCHIVE), archive
        )
        self.require_lock_stability(
            LockPolicy(doc_paths.education_lock_path, refresh_education, LABEL_EDUCATION_SOURCE), education
        )
        self._write_inventory_documents(repo_root, contract, rows, archive, education, paths=doc_paths)
        return rows


_DEFAULT_INVENTORY_MANAGER = InventoryManager()


def collect_inventory(
    repo_root: Path, contract: dict[str, Any], paths: DocumentationPaths | None = None
) -> list[dict[str, Any]]:
    return _DEFAULT_INVENTORY_MANAGER.collect_inventory(repo_root, contract, paths=paths)


def archive_entries(
    rows: Iterable[dict[str, Any]], contract: dict[str, Any]
) -> list[dict[str, Any]]:
    return _DEFAULT_INVENTORY_MANAGER.archive_entries(rows, contract)


def education_entries(
    rows: Iterable[dict[str, Any]], repo_root: Path, contract: dict[str, Any]
) -> list[dict[str, Any]]:
    return _DEFAULT_INVENTORY_MANAGER.education_entries(rows, repo_root, contract)


def require_lock_stability(policy: LockPolicy, current_entries: list[dict[str, Any]]) -> None:
    return _DEFAULT_INVENTORY_MANAGER.require_lock_stability(policy, current_entries)


def write_inventory(
    repo_root: Path,
    contract: dict[str, Any],
    args: Any,
    paths: DocumentationPaths | None = None,
) -> list[dict[str, Any]]:
    return _DEFAULT_INVENTORY_MANAGER.write_inventory(repo_root, contract, args, paths=paths)


__all__ = [
    "CLASSIFICATION_CONSTANTS",
    "ClassificationContext",
    "SourceClassifier",
    "classify_source",
    "DISCOVERY_CONSTANTS",
    "SourceDiscovery",
    "sha256_file",
    "sha256_file_with_size",
    "hash_stable_paths",
    "git_discovered_paths",
    "INVENTORY_CONSTANTS",
    "InventoryContext",
    "LockPolicy",
    "InventoryManager",
    "collect_inventory",
    "archive_entries",
    "education_entries",
    "require_lock_stability",
    "write_inventory",
]
