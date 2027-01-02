"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

import json
from dataclasses import dataclass, field
from pathlib import Path
from typing import Any

from .configuration import load_json
from .domain import (
    ARCHIVE_LOCK_PATH,
    DOC_ROOT,
    DocumentationPaths,
    Findings,
)
from .inventory import archive_entries

# ==============================================================================
# Archive Lock Validation Constants (review table: ARCHIVE_VALIDATION_CONSTANTS)
# ==============================================================================

KEY_ENTRIES = "entries"
KEY_SOURCE_PATH = "source_path"
KEY_SOURCE_SHA256 = "source_sha256"
KEY_RAW_PATH = "raw_path"
KEY_RECORD_PATH = "record_path"
KEY_RAW_SHA256 = "raw_sha256"

RAW_ENTRY_KEYS = (KEY_RAW_PATH, KEY_RECORD_PATH, KEY_RAW_SHA256)

ARCHIVE_MANIFEST_PARTS = ("archive", "records", "manifest.jsonl")
ENCODING_UTF8 = "utf-8"
CHAR_SLASH = "/"
UNKNOWN_FALLBACK = "unknown"

ERR_MISSING_ARCHIVE_LOCK = "Missing archive-lock.json"
ERR_ARCHIVE_LOCK_LACKS_ENTRIES = "archive-lock.json lacks entries"
ERR_RAW_ARCHIVE_LOCK_MISMATCH = "Raw archive lock mismatch ({count} path(s)); first: {first}"
MSG_CHECKED_RAW_ARCHIVE = "raw archive preservation ({count} files)"

ERR_INVALID_MANIFEST_JSON = "Invalid archive record manifest at line {line}: {error}"
ERR_MANIFEST_LINE_NOT_OBJECT = "Archive record manifest line {line} is not an object"
ERR_MANIFEST_MISSING_KEYS = "Archive record manifest line {line} lacks raw_path, raw_sha256, or record_path"
ERR_MANIFEST_DUPLICATE_RAW = "Archive record manifest maps a raw source twice: {raw_path}"
ERR_MANIFEST_HASH_MISMATCH = "Archive record hash does not match raw evidence: {raw_path}"
ERR_RECORD_ESCAPES_ROOT = "Archive record escapes documentation root: {record_path}"
ERR_RECORD_MISSING = "Archive record is missing: {record_path}"
ERR_MANIFEST_REQUIRED = "Archive record manifest is required for the final documentation stage"
WARN_MANIFEST_PENDING = "Archive record manifest is pending during foundation stage"
ERR_CANNOT_READ_MANIFEST = "Cannot read archive record manifest: {error}"
ERR_COVERAGE_NOT_ONE_TO_ONE = "Archive record coverage is not one-to-one; first mismatch: {first}"
MSG_CHECKED_READER_RECORDS = "archive reader-record coverage ({count} records)"

ARCHIVE_VALIDATION_CONSTANTS: dict[str, Any] = {
    "key_entries": KEY_ENTRIES,
    "key_source_path": KEY_SOURCE_PATH,
    "key_source_sha256": KEY_SOURCE_SHA256,
    "key_raw_path": KEY_RAW_PATH,
    "key_record_path": KEY_RECORD_PATH,
    "key_raw_sha256": KEY_RAW_SHA256,
    "raw_entry_keys": RAW_ENTRY_KEYS,
    "archive_manifest_parts": ARCHIVE_MANIFEST_PARTS,
    "encoding_utf8": ENCODING_UTF8,
    "char_slash": CHAR_SLASH,
    "unknown_fallback": UNKNOWN_FALLBACK,
    "err_missing_archive_lock": ERR_MISSING_ARCHIVE_LOCK,
    "err_archive_lock_lacks_entries": ERR_ARCHIVE_LOCK_LACKS_ENTRIES,
    "err_raw_archive_lock_mismatch": ERR_RAW_ARCHIVE_LOCK_MISMATCH,
    "msg_checked_raw_archive": MSG_CHECKED_RAW_ARCHIVE,
    "err_invalid_manifest_json": ERR_INVALID_MANIFEST_JSON,
    "err_manifest_line_not_object": ERR_MANIFEST_LINE_NOT_OBJECT,
    "err_manifest_missing_keys": ERR_MANIFEST_MISSING_KEYS,
    "err_manifest_duplicate_raw": ERR_MANIFEST_DUPLICATE_RAW,
    "err_manifest_hash_mismatch": ERR_MANIFEST_HASH_MISMATCH,
    "err_record_escapes_root": ERR_RECORD_ESCAPES_ROOT,
    "err_record_missing": ERR_RECORD_MISSING,
    "err_manifest_required": ERR_MANIFEST_REQUIRED,
    "warn_manifest_pending": WARN_MANIFEST_PENDING,
    "err_cannot_read_manifest": ERR_CANNOT_READ_MANIFEST,
    "err_coverage_not_one_to_one": ERR_COVERAGE_NOT_ONE_TO_ONE,
    "msg_checked_reader_records": MSG_CHECKED_READER_RECORDS,
}


# ==============================================================================
# Archive Lock Validator Class
# ==============================================================================


@dataclass(slots=True)
class ArchiveCoverage:
    expected: dict[str, str | None]
    seen: dict[str, dict[str, Any]]
    documentation_root: str
    findings: Findings
    seen_records: dict[str, str] = field(default_factory=dict)
    doc_root: Path = field(default_factory=lambda: DOC_ROOT)


class ArchiveLockValidator:
    """Validates archive lock files and reader-facing record manifest coverage."""

    def check_archive_lock(
        self,
        current: list[dict[str, Any]],
        contract: dict[str, Any],
        findings: Findings,
        paths: DocumentationPaths | None = None,
    ) -> None:
        lock_path = paths.archive_lock_path if paths is not None else ARCHIVE_LOCK_PATH
        if not lock_path.exists():
            findings.error(ERR_MISSING_ARCHIVE_LOCK)
            return
        document = load_json(lock_path)
        entries = document.get(KEY_ENTRIES)
        if not isinstance(entries, list):
            findings.error(ERR_ARCHIVE_LOCK_LACKS_ENTRIES)
            return
        locked = {
            entry.get(KEY_SOURCE_PATH): entry.get(KEY_SOURCE_SHA256)
            for entry in entries
            if isinstance(entry, dict)
        }
        actual = {
            entry[KEY_SOURCE_PATH]: entry[KEY_SOURCE_SHA256]
            for entry in archive_entries(current, contract)
        }
        if locked != actual:
            changed = sorted(set(locked) ^ set(actual))
            changed.extend(path for path in set(locked) & set(actual) if locked[path] != actual[path])
            unique_changed = sorted(set(changed))
            findings.error(
                ERR_RAW_ARCHIVE_LOCK_MISMATCH.format(
                    count=len(unique_changed),
                    first=unique_changed[0] if unique_changed else UNKNOWN_FALLBACK,
                )
            )
        findings.checked(MSG_CHECKED_RAW_ARCHIVE.format(count=len(actual)))

    def _archive_entry(self, number: int, line: str, coverage: ArchiveCoverage) -> None:
        try:
            entry = json.loads(line)
        except json.JSONDecodeError as error:
            coverage.findings.error(ERR_INVALID_MANIFEST_JSON.format(line=number, error=error))
            return
        if not isinstance(entry, dict):
            coverage.findings.error(ERR_MANIFEST_LINE_NOT_OBJECT.format(line=number))
            return
        raw_path, record_path, raw_hash = (entry.get(key) for key in RAW_ENTRY_KEYS)
        if not all(isinstance(value, str) for value in (raw_path, record_path, raw_hash)):
            coverage.findings.error(ERR_MANIFEST_MISSING_KEYS.format(line=number))
            return
        source_path = f"{coverage.documentation_root}/{raw_path.lstrip(CHAR_SLASH)}"
        if source_path in coverage.seen:
            coverage.findings.error(ERR_MANIFEST_DUPLICATE_RAW.format(raw_path=raw_path))
            return
        if record_path in coverage.seen_records:
            first_raw = coverage.seen_records[record_path]
            coverage.findings.error(
                ERR_COVERAGE_NOT_ONE_TO_ONE.format(
                    first=f"duplicate record {record_path} used by {first_raw} and {source_path}"
                )
            )
            return
        coverage.seen[source_path] = entry
        coverage.seen_records[record_path] = source_path
        if coverage.expected.get(source_path) != raw_hash:
            coverage.findings.error(ERR_MANIFEST_HASH_MISMATCH.format(raw_path=raw_path))
        record = coverage.doc_root.joinpath(*record_path.split(CHAR_SLASH))
        try:
            record.resolve().relative_to(coverage.doc_root.resolve())
        except ValueError:
            coverage.findings.error(ERR_RECORD_ESCAPES_ROOT.format(record_path=record_path))
            return
        if not record.is_file():
            coverage.findings.error(ERR_RECORD_MISSING.format(record_path=record_path))

    def check_archive_record_coverage(
        self,
        current: list[dict[str, Any]],
        contract: dict[str, Any],
        findings: Findings,
        *,
        required: bool,
        paths: DocumentationPaths | None = None,
    ) -> None:
        doc_root = paths.doc_root if paths is not None else DOC_ROOT
        manifest = paths.archive_manifest_path if paths is not None else DOC_ROOT.joinpath(*ARCHIVE_MANIFEST_PARTS)
        if not manifest.exists():
            findings.error(ERR_MANIFEST_REQUIRED) if required else findings.warning(WARN_MANIFEST_PENDING)
            return
        expected = {
            row[KEY_SOURCE_PATH]: row[KEY_SOURCE_SHA256]
            for row in archive_entries(current, contract)
        }
        coverage = ArchiveCoverage(
            expected,
            {},
            contract["documentation_root"].rstrip(CHAR_SLASH),
            findings,
            seen_records={},
            doc_root=doc_root,
        )
        try:
            lines = manifest.read_text(encoding=ENCODING_UTF8).splitlines()
        except (OSError, UnicodeDecodeError) as error:
            findings.error(ERR_CANNOT_READ_MANIFEST.format(error=error))
            return
        for number, line in enumerate(lines, start=1):
            if line.strip():
                self._archive_entry(number, line, coverage)
        if set(coverage.seen) != set(expected):
            mismatch = sorted(set(expected) ^ set(coverage.seen))
            findings.error(
                ERR_COVERAGE_NOT_ONE_TO_ONE.format(
                    first=mismatch[0] if mismatch else UNKNOWN_FALLBACK
                )
            )
        elif len(coverage.seen_records) != len(coverage.seen):
            findings.error(
                ERR_COVERAGE_NOT_ONE_TO_ONE.format(
                    first="duplicate record destination detected"
                )
            )
        findings.checked(MSG_CHECKED_READER_RECORDS.format(count=len(coverage.seen)))


_DEFAULT_ARCHIVE_VALIDATOR = ArchiveLockValidator()


def check_archive_lock(
    current: list[dict[str, Any]],
    contract: dict[str, Any],
    findings: Findings,
    paths: DocumentationPaths | None = None,
) -> None:
    return _DEFAULT_ARCHIVE_VALIDATOR.check_archive_lock(current, contract, findings, paths=paths)


def check_archive_record_coverage(
    current: list[dict[str, Any]],
    contract: dict[str, Any],
    findings: Findings,
    *,
    required: bool,
    paths: DocumentationPaths | None = None,
) -> None:
    return _DEFAULT_ARCHIVE_VALIDATOR.check_archive_record_coverage(
        current, contract, findings, required=required, paths=paths
    )
