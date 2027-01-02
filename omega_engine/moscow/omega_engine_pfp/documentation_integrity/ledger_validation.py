"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass
from pathlib import Path
from typing import Any

from .archive_lock_validation import (
    ARCHIVE_VALIDATION_CONSTANTS,
    ArchiveCoverage,
    ArchiveLockValidator,
    check_archive_lock,
    check_archive_record_coverage,
)
from .configuration import load_json
from .domain import (
    MAPPING_STATUSES,
    MIGRATION_MAP_PATH,
    DocumentationPaths,
    Findings,
    absolute_repo_path,
    get_documentation_paths,
    is_document_relative_path,
)
from .education_lock_validation import (
    EDUCATION_VALIDATION_CONSTANTS,
    EducationLockValidator,
    check_education_lock,
)

# ==============================================================================
# Ledger Validation Constants (review table: LEDGER_VALIDATION_CONSTANTS)
# ==============================================================================

FIELD_SCHEMA_VERSION = "schema_version"
FIELD_SOURCE_PATH = "source_path"
FIELD_SOURCE_ROOT = "source_root"
FIELD_ENTRY_TYPE = "entry_type"
FIELD_CONTENT_TYPE = "content_type"
FIELD_SOURCE_SHA256 = "source_sha256"
FIELD_HASH_STATUS = "hash_status"
FIELD_SIZE_BYTES = "size_bytes"
FIELD_GIT_STATE = "git_state"
FIELD_SOURCE_REVISION = "source_revision"
FIELD_PRIMARY_DISPOSITION = "primary_disposition"
FIELD_CONTRIBUTION = "contribution"
FIELD_DESTINATION_DOCS = "destination_docs"
FIELD_MAPPING_STATUS = "mapping_status"
FIELD_CLAIM_STATUS = "claim_status"
FIELD_AUTHORITY_EFFECT = "authority_effect"
FIELD_VERIFICATION = "verification"
FIELD_EXEMPTION_REASON = "exemption_reason"
FIELD_REVIEW_STATE = "review_state"

FIELD_MAPPINGS = "mappings"
FIELD_DOCUMENTATION_ROOT = "documentation_root"
FIELD_ALLOWED_DISPOSITIONS = "allowed_dispositions"
FIELD_ALLOWED_CLAIM_STATUSES = "allowed_claim_statuses"
FIELD_GENERATED_CONTROL_ARTIFACTS = "generated_control_artifacts"

REQUIRED_LEDGER_FIELDS: set[str] = {
    FIELD_SCHEMA_VERSION,
    FIELD_SOURCE_PATH,
    FIELD_SOURCE_ROOT,
    FIELD_ENTRY_TYPE,
    FIELD_CONTENT_TYPE,
    FIELD_SOURCE_SHA256,
    FIELD_HASH_STATUS,
    FIELD_SIZE_BYTES,
    FIELD_GIT_STATE,
    FIELD_SOURCE_REVISION,
    FIELD_PRIMARY_DISPOSITION,
    FIELD_CONTRIBUTION,
    FIELD_DESTINATION_DOCS,
    FIELD_MAPPING_STATUS,
    FIELD_CLAIM_STATUS,
    FIELD_AUTHORITY_EFFECT,
    FIELD_VERIFICATION,
    FIELD_EXEMPTION_REASON,
    FIELD_REVIEW_STATE,
}

STATE_IGNORED = "ignored"
STATE_ACCESS_BLOCKED = "access_blocked"
TRANSIENT_GIT_STATES = {STATE_IGNORED, STATE_ACCESS_BLOCKED}

ENTRY_TYPE_FILE = "file"
STATUS_EXEMPT = "exempt"
AUTHORITY_EFFECT_NONE = "None"
UNKNOWN_SOURCE = "<unknown>"
CHAR_SLASH = "/"

MIGRATION_COMPARE_KEYS = (
    FIELD_DESTINATION_DOCS,
    FIELD_MAPPING_STATUS,
    FIELD_CLAIM_STATUS,
    FIELD_AUTHORITY_EFFECT,
    FIELD_EXEMPTION_REASON,
)

REQUIRED_ROW_STRING_FIELDS = (FIELD_CONTRIBUTION, FIELD_VERIFICATION)

ERR_ROW_LACKS_SOURCE_PATH = "Ledger row lacks a string source_path"
ERR_DUPLICATE_ROW = "Duplicate ledger row for {source_path}"
ERR_OMITS_DISCOVERED_PATHS = "Ledger omits {count} discovered source path(s), first: {first}"
ERR_OMITS_STABLE_PATHS = "Ledger omits {count} stable source path(s), first: {first}"
ERR_STALE_STABLE_PATHS = "Ledger has {count} stale stable path(s), first: {first}"
ERR_DESTINATION_DOCS_TYPE = "destination_docs must be a string list for {path}"
ERR_NO_DESTINATION_NO_EXEMPTION = "{path} has neither a destination nor an exemption rationale"
ERR_RATIONALE_WITHOUT_EXEMPT_STATUS = "{path} has an exemption rationale but is not marked exempt"
ERR_EXEMPT_LACKS_RATIONALE = "Exempt mapping for {path} lacks a rationale"
ERR_CONTROL_ARTIFACT_LEAKED = "Generated control artifact leaked into source ledger: {path}"
ERR_UNKNOWN_DISPOSITION = "Unknown disposition for {path}: {disposition}"
ERR_UNKNOWN_CLAIM = "Unknown claim status for {path}: {claim}"
ERR_UNKNOWN_MAPPING_STATUS = "Unknown or unfinished mapping status for {path}: {status}"
ERR_AUTHORITY_EFFECT_NOT_NONE = "AuthorityEffect must remain None for {path}"
ERR_MISSING_FIELD = "Missing {field} for {path}"
ERR_TRANSIENT_CLAIM_HASH = "Transient row {path} must not claim a payload hash"
ERR_STABLE_LACKS_HASH = "Stable source row {path} lacks a SHA-256 hash"
ERR_SOURCE_HASH_DRIFT = "Source hash drift for {path}; rerun inventory after reviewing its destination"
ERR_SOURCE_UNREADABLE = "Tracked source file is unreadable or access blocked: {path}"
ERR_ROW_LACKS_FIELDS = "Ledger row {path} lacks: {missing}"
MSG_CHECKED_COVERAGE = "ledger coverage and field contract ({count} rows)"

ERR_UNSAFE_DESTINATION = "Unsafe documentation destination for {source}: {destination!r}"
ERR_DESTINATION_ESCAPES_ROOT = "Documentation destination escapes the target root for {source}: {destination}"
ERR_DESTINATION_DOES_NOT_EXIST = "Ledger destination does not exist for {source}: {destination}"
MSG_CHECKED_DESTINATIONS = "ledger destination existence ({count} non-exempt target(s))"

ERR_MISSING_MIGRATION_MAP = "Missing migration-map.json"
ERR_MIGRATION_MAP_LACKS_MAPPINGS = "migration-map.json lacks mappings"
ERR_MIGRATION_MAP_OMITS = "Migration map omits {path}"
ERR_MIGRATION_MAP_DISAGREES = "Migration map disagrees with ledger for {path} ({key})"
ERR_MIGRATION_MAP_DUPLICATE = "Migration map contains duplicate or invalid source paths"
MSG_CHECKED_MIGRATION_MAP = "migration map ({count} entries)"

LEDGER_VALIDATION_CONSTANTS: dict[str, Any] = {
    "required_ledger_fields": sorted(REQUIRED_LEDGER_FIELDS),
    "transient_git_states": sorted(TRANSIENT_GIT_STATES),
    "entry_type_file": ENTRY_TYPE_FILE,
    "status_exempt": STATUS_EXEMPT,
    "authority_effect_none": AUTHORITY_EFFECT_NONE,
    "unknown_source": UNKNOWN_SOURCE,
    "migration_compare_keys": MIGRATION_COMPARE_KEYS,
    "required_row_string_fields": REQUIRED_ROW_STRING_FIELDS,
    "err_row_lacks_source_path": ERR_ROW_LACKS_SOURCE_PATH,
    "err_duplicate_row": ERR_DUPLICATE_ROW,
    "err_omits_discovered_paths": ERR_OMITS_DISCOVERED_PATHS,
    "err_omits_stable_paths": ERR_OMITS_STABLE_PATHS,
    "err_stale_stable_paths": ERR_STALE_STABLE_PATHS,
    "err_destination_docs_type": ERR_DESTINATION_DOCS_TYPE,
    "err_no_destination_no_exemption": ERR_NO_DESTINATION_NO_EXEMPTION,
    "err_rationale_without_exempt_status": ERR_RATIONALE_WITHOUT_EXEMPT_STATUS,
    "err_exempt_lacks_rationale": ERR_EXEMPT_LACKS_RATIONALE,
    "err_control_artifact_leaked": ERR_CONTROL_ARTIFACT_LEAKED,
    "err_unknown_disposition": ERR_UNKNOWN_DISPOSITION,
    "err_unknown_claim": ERR_UNKNOWN_CLAIM,
    "err_unknown_mapping_status": ERR_UNKNOWN_MAPPING_STATUS,
    "err_authority_effect_not_none": ERR_AUTHORITY_EFFECT_NOT_NONE,
    "err_missing_field": ERR_MISSING_FIELD,
    "err_transient_claim_hash": ERR_TRANSIENT_CLAIM_HASH,
    "err_stable_lacks_hash": ERR_STABLE_LACKS_HASH,
    "err_source_hash_drift": ERR_SOURCE_HASH_DRIFT,
    "err_row_lacks_fields": ERR_ROW_LACKS_FIELDS,
    "msg_checked_coverage": MSG_CHECKED_COVERAGE,
    "err_unsafe_destination": ERR_UNSAFE_DESTINATION,
    "err_destination_escapes_root": ERR_DESTINATION_ESCAPES_ROOT,
    "err_destination_does_not_exist": ERR_DESTINATION_DOES_NOT_EXIST,
    "msg_checked_destinations": MSG_CHECKED_DESTINATIONS,
    "err_missing_migration_map": ERR_MISSING_MIGRATION_MAP,
    "err_migration_map_lacks_mappings": ERR_MIGRATION_MAP_LACKS_MAPPINGS,
    "err_migration_map_omits": ERR_MIGRATION_MAP_OMITS,
    "err_migration_map_disagrees": ERR_MIGRATION_MAP_DISAGREES,
    "err_migration_map_duplicate": ERR_MIGRATION_MAP_DUPLICATE,
    "msg_checked_migration_map": MSG_CHECKED_MIGRATION_MAP,
}


# ==============================================================================
# Ledger Policy & Validator Class
# ==============================================================================


@dataclass(frozen=True, slots=True)
class LedgerPolicy:
    allowed_dispositions: set[str]
    allowed_claims: set[str]
    controls: set[str]
    current: dict[str, dict[str, Any]]


class LedgerValidator:
    """Validates the source ledger integrity against discovery context and policy contracts."""

    def _index_ledger(self, rows: list[dict[str, Any]], findings: Findings) -> dict[str, dict[str, Any]]:
        by_path: dict[str, dict[str, Any]] = {}
        for row in rows:
            source_path = row.get(FIELD_SOURCE_PATH)
            if not isinstance(source_path, str):
                findings.error(ERR_ROW_LACKS_SOURCE_PATH)
                continue
            if source_path in by_path:
                findings.error(ERR_DUPLICATE_ROW.format(source_path=source_path))
            by_path[source_path] = row
        return by_path

    def _check_coverage(
        self,
        by_path: dict[str, dict[str, Any]],
        current_by_path: dict[str, dict[str, Any]],
        findings: Findings,
    ) -> None:
        stable_current = {
            path: row
            for path, row in current_by_path.items()
            if row[FIELD_GIT_STATE] not in TRANSIENT_GIT_STATES
        }
        missing = sorted(set(current_by_path) - set(by_path))
        if missing:
            findings.error(
                ERR_OMITS_DISCOVERED_PATHS.format(count=len(missing), first=missing[0])
            )
        stale = sorted(set(stable_current) - set(by_path))
        if stale:
            findings.error(ERR_OMITS_STABLE_PATHS.format(count=len(stale), first=stale[0]))
        stale_rows = sorted(
            path
            for path, row in by_path.items()
            if path not in current_by_path and row.get(FIELD_GIT_STATE) not in TRANSIENT_GIT_STATES
        )
        if stale_rows:
            findings.error(
                ERR_STALE_STABLE_PATHS.format(count=len(stale_rows), first=stale_rows[0])
            )

    def _check_mapping(self, path: str, row: dict[str, Any], findings: Findings) -> None:
        destinations = row.get(FIELD_DESTINATION_DOCS)
        valid = isinstance(destinations, list) and all(
            isinstance(item, str) and item.strip() for item in destinations
        )
        if not valid:
            findings.error(ERR_DESTINATION_DOCS_TYPE.format(path=path))
            return
        reason = row.get(FIELD_EXEMPTION_REASON)
        mapping_status = row.get(FIELD_MAPPING_STATUS)
        if not destinations and (not isinstance(reason, str) or not reason.strip()):
            findings.error(ERR_NO_DESTINATION_NO_EXEMPTION.format(path=path))
        elif not destinations and mapping_status != STATUS_EXEMPT:
            findings.error(ERR_RATIONALE_WITHOUT_EXEMPT_STATUS.format(path=path))
        elif destinations and mapping_status == STATUS_EXEMPT and not str(reason or "").strip():
            findings.error(ERR_EXEMPT_LACKS_RATIONALE.format(path=path))

    def _check_row_policy(
        self, path: str, row: dict[str, Any], policy: LedgerPolicy, findings: Findings
    ) -> None:
        if path in policy.controls:
            findings.error(ERR_CONTROL_ARTIFACT_LEAKED.format(path=path))
        for field in REQUIRED_ROW_STRING_FIELDS:
            val = row.get(field)
            if not isinstance(val, str) or not val.strip():
                findings.error(ERR_MISSING_FIELD.format(field=field, path=path))

        primary_disp = row.get(FIELD_PRIMARY_DISPOSITION)
        if not isinstance(primary_disp, str):
            findings.error(
                ERR_UNKNOWN_DISPOSITION.format(path=path, disposition=primary_disp)
            )
        elif primary_disp not in policy.allowed_dispositions:
            findings.error(
                ERR_UNKNOWN_DISPOSITION.format(path=path, disposition=primary_disp)
            )

        claim_status = row.get(FIELD_CLAIM_STATUS)
        if not isinstance(claim_status, str):
            findings.error(
                ERR_UNKNOWN_CLAIM.format(path=path, claim=claim_status)
            )
        elif claim_status not in policy.allowed_claims:
            findings.error(
                ERR_UNKNOWN_CLAIM.format(path=path, claim=claim_status)
            )

        mapping_status = row.get(FIELD_MAPPING_STATUS)
        if not isinstance(mapping_status, str):
            findings.error(
                ERR_UNKNOWN_MAPPING_STATUS.format(path=path, status=mapping_status)
            )
        elif mapping_status not in MAPPING_STATUSES:
            findings.error(
                ERR_UNKNOWN_MAPPING_STATUS.format(path=path, status=mapping_status)
            )

        if row.get(FIELD_AUTHORITY_EFFECT) != AUTHORITY_EFFECT_NONE:
            findings.error(ERR_AUTHORITY_EFFECT_NOT_NONE.format(path=path))

    def _check_row_hash(
        self, path: str, row: dict[str, Any], policy: LedgerPolicy, findings: Findings
    ) -> None:
        git_state = row.get(FIELD_GIT_STATE)
        source_sha256 = row.get(FIELD_SOURCE_SHA256)
        if git_state in TRANSIENT_GIT_STATES and source_sha256 is not None:
            findings.error(ERR_TRANSIENT_CLAIM_HASH.format(path=path))
        stable_file = (
            row.get(FIELD_ENTRY_TYPE) == ENTRY_TYPE_FILE
            and git_state not in TRANSIENT_GIT_STATES
        )
        if stable_file and not isinstance(source_sha256, str):
            findings.error(ERR_STABLE_LACKS_HASH.format(path=path))
        actual = policy.current.get(path)
        if actual:
            actual_hash = actual.get(FIELD_SOURCE_SHA256)
            if stable_file and actual_hash is None:
                findings.error(ERR_SOURCE_UNREADABLE.format(path=path))
            elif actual_hash is not None and source_sha256 != actual_hash:
                findings.error(ERR_SOURCE_HASH_DRIFT.format(path=path))

    def _check_ledger_row(
        self, path: str, row: dict[str, Any], policy: LedgerPolicy, findings: Findings
    ) -> None:
        if missing := sorted(REQUIRED_LEDGER_FIELDS - set(row)):
            findings.error(ERR_ROW_LACKS_FIELDS.format(path=path, missing=", ".join(missing)))
            return
        self._check_row_policy(path, row, policy, findings)
        self._check_mapping(path, row, findings)
        self._check_row_hash(path, row, policy, findings)

    def check_ledger(
        self,
        rows: list[dict[str, Any]],
        current: list[dict[str, Any]],
        contract: dict[str, Any],
        findings: Findings,
    ) -> None:
        by_path = self._index_ledger(rows, findings)
        current_by_path = {row[FIELD_SOURCE_PATH]: row for row in current}
        self._check_coverage(by_path, current_by_path, findings)
        policy = LedgerPolicy(
            set(contract[FIELD_ALLOWED_DISPOSITIONS]),
            set(contract[FIELD_ALLOWED_CLAIM_STATUSES]),
            set(contract[FIELD_GENERATED_CONTROL_ARTIFACTS]),
            current_by_path,
        )
        for path, row in by_path.items():
            self._check_ledger_row(path, row, policy, findings)
        findings.checked(MSG_CHECKED_COVERAGE.format(count=len(rows)))

    def check_destination_targets(
        self, repo_root: Path, rows: list[dict[str, Any]], contract: dict[str, Any], findings: Findings
    ) -> None:
        """Require every non-exempt ledger destination to resolve to a real target file."""
        documentation_root = absolute_repo_path(repo_root, contract[FIELD_DOCUMENTATION_ROOT]).resolve()
        checked = 0
        for row in rows:
            if row.get(FIELD_MAPPING_STATUS) == STATUS_EXEMPT:
                continue
            source = row.get(FIELD_SOURCE_PATH, UNKNOWN_SOURCE)
            destinations = row.get(FIELD_DESTINATION_DOCS)
            if not isinstance(destinations, list):
                continue
            for destination in destinations:
                if not isinstance(destination, str) or not is_document_relative_path(destination):
                    findings.error(ERR_UNSAFE_DESTINATION.format(source=source, destination=destination))
                    continue
                target = documentation_root.joinpath(*destination.split(CHAR_SLASH))
                try:
                    target.resolve().relative_to(documentation_root)
                except ValueError:
                    findings.error(
                        ERR_DESTINATION_ESCAPES_ROOT.format(source=source, destination=destination)
                    )
                    continue
                if not target.is_file():
                    findings.error(ERR_DESTINATION_DOES_NOT_EXIST.format(source=source, destination=destination))
                    continue
                checked += 1
        findings.checked(MSG_CHECKED_DESTINATIONS.format(count=checked))

    def check_migration_map(
        self, rows: list[dict[str, Any]], findings: Findings, paths: DocumentationPaths | None = None
    ) -> None:
        migration_map_path = paths.migration_map_path if paths is not None else MIGRATION_MAP_PATH
        if not migration_map_path.exists():
            findings.error(ERR_MISSING_MIGRATION_MAP)
            return
        document = load_json(migration_map_path)
        entries = document.get(FIELD_MAPPINGS)
        if not isinstance(entries, list):
            findings.error(ERR_MIGRATION_MAP_LACKS_MAPPINGS)
            return
        mapping = {entry.get(FIELD_SOURCE_PATH): entry for entry in entries if isinstance(entry, dict)}
        for row in rows:
            entry = mapping.get(row[FIELD_SOURCE_PATH])
            if entry is None:
                findings.error(ERR_MIGRATION_MAP_OMITS.format(path=row[FIELD_SOURCE_PATH]))
                continue
            for key in MIGRATION_COMPARE_KEYS:
                if entry.get(key) != row.get(key):
                    findings.error(
                        ERR_MIGRATION_MAP_DISAGREES.format(
                            path=row[FIELD_SOURCE_PATH], key=key
                        )
                    )
        if len(mapping) != len(entries):
            findings.error(ERR_MIGRATION_MAP_DUPLICATE)
        findings.checked(MSG_CHECKED_MIGRATION_MAP.format(count=len(entries)))


_DEFAULT_LEDGER_VALIDATOR = LedgerValidator()


def check_ledger(
    rows: list[dict[str, Any]],
    current: list[dict[str, Any]],
    contract: dict[str, Any],
    findings: Findings,
) -> None:
    return _DEFAULT_LEDGER_VALIDATOR.check_ledger(rows, current, contract, findings)


def check_destination_targets(
    repo_root: Path, rows: list[dict[str, Any]], contract: dict[str, Any], findings: Findings
) -> None:
    return _DEFAULT_LEDGER_VALIDATOR.check_destination_targets(
        repo_root, rows, contract, findings
    )


def check_migration_map(
    rows: list[dict[str, Any]], findings: Findings, paths: DocumentationPaths | None = None
) -> None:
    return _DEFAULT_LEDGER_VALIDATOR.check_migration_map(rows, findings, paths=paths)


__all__ = [
    "ARCHIVE_VALIDATION_CONSTANTS",
    "ArchiveCoverage",
    "ArchiveLockValidator",
    "check_archive_lock",
    "check_archive_record_coverage",
    "EDUCATION_VALIDATION_CONSTANTS",
    "EducationLockValidator",
    "check_education_lock",
    "LEDGER_VALIDATION_CONSTANTS",
    "REQUIRED_LEDGER_FIELDS",
    "LedgerPolicy",
    "LedgerValidator",
    "check_ledger",
    "check_destination_targets",
    "check_migration_map",
]
