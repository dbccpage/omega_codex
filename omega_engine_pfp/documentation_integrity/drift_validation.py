"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import json
from pathlib import Path
from typing import Any

from .configuration import load_exemptions
from .domain import DocumentationPaths, Findings, get_documentation_paths, repo_relative
from .git_adapter import git_changed_paths, git_show

# ==============================================================================
# Drift Validation Constants (review table: DRIFT_CONSTANTS)
# ==============================================================================

PATH_SEPARATOR = "/"

KEY_SOURCE_PATH = "source_path"
KEY_RAW_ARCHIVE_PREFIX = "raw_archive_prefix"
KEY_SOURCE_ROOTS = "source_roots"
KEY_PATH = "path"
KEY_ID = "id"
KEY_SOURCE_DRIFT_ROOTS = "source_drift_roots"
KEY_DOCUMENTATION_ROOT = "documentation_root"
KEY_REASON = "reason"
KEY_DESTINATION_DOCS = "destination_docs"
KEY_MAPPING_STATUS = "mapping_status"
KEY_EXEMPTION_REASON = "exemption_reason"

ID_EDUCATION = "education"

TRACKED_MAPPING_KEYS = (KEY_DESTINATION_DOCS, KEY_MAPPING_STATUS, KEY_EXEMPTION_REASON)

ERR_RAW_ARCHIVE_IMMUTABLE = "Raw archive is immutable; changed path: {path}"
ERR_EDUCATION_SOURCE_IMMUTABLE = (
    "Education source is immutable in this documentation estate; changed path: {path}"
)
ERR_CHANGED_SOURCE_LACKS_LEDGER = "Changed source lacks a documentation ledger entry: {path}"
ERR_CHANGED_SOURCE_INVALID_MAP = "Changed source has invalid destination map: {path}"
ERR_CHANGED_SOURCE_NEEDS_UPDATE = (
    "Changed source {path} needs an affected documentation page change, a mapping update, or a checked-in exemption."
)

CHECKED_RAW_ARCHIVE_DIFF_GUARD = "raw archive diff guard"
CHECKED_EDUCATION_SOURCE_DIFF_GUARD = "education source diff guard"
CHECKED_SOURCE_DRIFT_NO_CHANGES = "source-to-documentation drift guard (no source changes)"
CHECKED_SOURCE_DRIFT_CHANGES = "source-to-documentation drift guard ({count} source changes)"

DRIFT_CONSTANTS: dict[str, Any] = {
    "path_separator": PATH_SEPARATOR,
    "key_source_path": KEY_SOURCE_PATH,
    "key_raw_archive_prefix": KEY_RAW_ARCHIVE_PREFIX,
    "key_source_roots": KEY_SOURCE_ROOTS,
    "key_path": KEY_PATH,
    "key_id": KEY_ID,
    "key_source_drift_roots": KEY_SOURCE_DRIFT_ROOTS,
    "key_documentation_root": KEY_DOCUMENTATION_ROOT,
    "key_reason": KEY_REASON,
    "key_destination_docs": KEY_DESTINATION_DOCS,
    "key_mapping_status": KEY_MAPPING_STATUS,
    "key_exemption_reason": KEY_EXEMPTION_REASON,
    "id_education": ID_EDUCATION,
    "tracked_mapping_keys": list(TRACKED_MAPPING_KEYS),
    "err_raw_archive_immutable": ERR_RAW_ARCHIVE_IMMUTABLE,
    "err_education_source_immutable": ERR_EDUCATION_SOURCE_IMMUTABLE,
    "err_changed_source_lacks_ledger": ERR_CHANGED_SOURCE_LACKS_LEDGER,
    "err_changed_source_invalid_map": ERR_CHANGED_SOURCE_INVALID_MAP,
    "err_changed_source_needs_update": ERR_CHANGED_SOURCE_NEEDS_UPDATE,
    "checked_raw_archive_diff_guard": CHECKED_RAW_ARCHIVE_DIFF_GUARD,
    "checked_education_source_diff_guard": CHECKED_EDUCATION_SOURCE_DIFF_GUARD,
    "checked_source_drift_no_changes": CHECKED_SOURCE_DRIFT_NO_CHANGES,
    "checked_source_drift_changes": CHECKED_SOURCE_DRIFT_CHANGES,
}


# ---------------------------------------------------------------------------
# Drift Validator Class
# ---------------------------------------------------------------------------


class DriftValidator:
    """Validates source drift, immutability of raw archive and education source."""

    def load_base_ledger(
        self, repo_root: Path, base: str, paths: DocumentationPaths | None = None
    ) -> dict[str, dict[str, Any]]:
        doc_paths = paths if paths is not None else get_documentation_paths(repo_root)
        relative = repo_relative(repo_root, doc_paths.ledger_path)
        text = git_show(repo_root, base, relative)
        if text is None:
            return {}
        rows: dict[str, dict[str, Any]] = {}
        for line in text.splitlines():
            if line.strip():
                value = json.loads(line)
                if isinstance(value, dict) and isinstance(value.get(KEY_SOURCE_PATH), str):
                    rows[value[KEY_SOURCE_PATH]] = value
        return rows

    def check_changed_raw_archive(
        self, repo_root: Path, contract: dict[str, Any], base: str, findings: Findings
    ) -> None:
        changed = git_changed_paths(repo_root, base)
        prefix = contract[KEY_RAW_ARCHIVE_PREFIX].rstrip(PATH_SEPARATOR) + PATH_SEPARATOR
        raw_changes = sorted(path for path in changed if path.startswith(prefix))
        if raw_changes:
            findings.error(ERR_RAW_ARCHIVE_IMMUTABLE.format(path=raw_changes[0]))
        findings.checked(CHECKED_RAW_ARCHIVE_DIFF_GUARD)

    def check_changed_education_source(
        self, repo_root: Path, contract: dict[str, Any], base: str, findings: Findings
    ) -> None:
        """Keep the curriculum source immutable; only its byte copies belong here."""
        education_root = next(
            entry[KEY_PATH].rstrip(PATH_SEPARATOR) + PATH_SEPARATOR
            for entry in contract[KEY_SOURCE_ROOTS]
            if entry[KEY_ID] == ID_EDUCATION
        )
        changed = git_changed_paths(repo_root, base)
        source_changes = sorted(path for path in changed if path.startswith(education_root))
        if source_changes:
            findings.error(ERR_EDUCATION_SOURCE_IMMUTABLE.format(path=source_changes[0]))
        findings.checked(CHECKED_EDUCATION_SOURCE_DIFF_GUARD)

    def check_source_drift(
        self,
        repo_root: Path,
        rows: list[dict[str, Any]],
        contract: dict[str, Any],
        base: str,
        findings: Findings,
        paths: DocumentationPaths | None = None,
    ) -> None:
        changed = git_changed_paths(repo_root, base)
        drift_roots = tuple(
            root.rstrip(PATH_SEPARATOR) + PATH_SEPARATOR for root in contract[KEY_SOURCE_DRIFT_ROOTS]
        )
        source_changes = sorted(path for path in changed if path.startswith(drift_roots))
        if not source_changes:
            findings.checked(CHECKED_SOURCE_DRIFT_NO_CHANGES)
            return
        current = {row[KEY_SOURCE_PATH]: row for row in rows}
        previous = self.load_base_ledger(repo_root, base, paths=paths)
        documentation_root = contract[KEY_DOCUMENTATION_ROOT].rstrip(PATH_SEPARATOR) + PATH_SEPARATOR
        document_changes = {
            path[len(documentation_root) :]
            for path in changed
            if path.startswith(documentation_root)
        }
        doc_paths = paths if paths is not None else get_documentation_paths(repo_root)
        exemptions = load_exemptions(repo_root=repo_root, path=doc_paths.exemptions_path)
        for source_path in source_changes:
            row = current.get(source_path) or previous.get(source_path)
            if row is None:
                findings.error(ERR_CHANGED_SOURCE_LACKS_LEDGER.format(path=source_path))
                continue
            exemption = exemptions.get(source_path)
            if exemption is not None and exemption.get(KEY_REASON):
                continue
            destinations = row.get(KEY_DESTINATION_DOCS, [])
            if not isinstance(destinations, list):
                findings.error(ERR_CHANGED_SOURCE_INVALID_MAP.format(path=source_path))
                continue
            document_updated = any(destination in document_changes for destination in destinations)
            previous_row = previous.get(source_path, {})
            mapping_updated = any(
                row.get(key) != previous_row.get(key)
                for key in TRACKED_MAPPING_KEYS
            )
            if not document_updated and not mapping_updated:
                findings.error(ERR_CHANGED_SOURCE_NEEDS_UPDATE.format(path=source_path))
        findings.checked(CHECKED_SOURCE_DRIFT_CHANGES.format(count=len(source_changes)))


# ---------------------------------------------------------------------------
# Module-level convenience functions
# ---------------------------------------------------------------------------

_DEFAULT_DRIFT_VALIDATOR = DriftValidator()


def load_base_ledger(
    repo_root: Path, base: str, paths: DocumentationPaths | None = None
) -> dict[str, dict[str, Any]]:
    return _DEFAULT_DRIFT_VALIDATOR.load_base_ledger(repo_root, base, paths=paths)


def check_changed_raw_archive(
    repo_root: Path, contract: dict[str, Any], base: str, findings: Findings
) -> None:
    _DEFAULT_DRIFT_VALIDATOR.check_changed_raw_archive(repo_root, contract, base, findings)


def check_changed_education_source(
    repo_root: Path, contract: dict[str, Any], base: str, findings: Findings
) -> None:
    _DEFAULT_DRIFT_VALIDATOR.check_changed_education_source(repo_root, contract, base, findings)


def check_source_drift(
    repo_root: Path,
    rows: list[dict[str, Any]],
    contract: dict[str, Any],
    base: str,
    findings: Findings,
    paths: DocumentationPaths | None = None,
) -> None:
    _DEFAULT_DRIFT_VALIDATOR.check_source_drift(
        repo_root, rows, contract, base, findings, paths=paths
    )
