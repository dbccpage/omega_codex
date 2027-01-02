"""Documentation-integrity bounded-context module. AuthorityEffect: None."""

from __future__ import annotations

from pathlib import Path
from typing import Any

from .configuration import load_json
from .domain import (
    EDUCATION_LOCK_PATH,
    DocumentationPaths,
    Findings,
    absolute_repo_path,
    get_documentation_paths,
)
from .inventory import education_entries, sha256_file

# ==============================================================================
# Education Lock Validation Constants (review table: EDUCATION_VALIDATION_CONSTANTS)
# ==============================================================================

KEY_ENTRIES = "entries"
KEY_SOURCE_PATH = "source_path"
KEY_COPY_SET = "copy_set"
KEY_SOURCE_SHA256 = "source_sha256"
KEY_DESTINATION_PATH = "destination_path"
KEY_DESTINATION_SHA256 = "destination_sha256"
KEY_COPY_STATUS = "copy_status"

EDUCATION_ENTRY_COMPARE_KEYS = (KEY_COPY_SET, KEY_SOURCE_SHA256, KEY_DESTINATION_PATH)

STATUS_PENDING_COPY = "pending_copy"
STATUS_VERIFIED = "verified"

ERR_MISSING_EDUCATION_LOCK = "Missing education-copy-lock.json"
ERR_EDUCATION_LOCK_LACKS_ENTRIES = "education-copy-lock.json lacks entries"
ERR_EDUCATION_LOCK_NOT_EXACT = (
    "Education copy lock does not cover exactly the declared curriculum copy sets"
)
ERR_EDUCATION_LOCK_DRIFT = "Education source lock drift for {source_path} ({key})"
ERR_EDUCATION_LOCK_INCONSISTENT = (
    "Education copy lock is inconsistent for pending source {source_path}"
)
ERR_BYTE_COPY_MISMATCH = "Byte-copy mismatch for {source_path}"
ERR_EDUCATION_LOCK_NEEDS_REFRESH = "Education copy lock needs refresh for {source_path}"
ERR_COPIES_STILL_PENDING = "{count} required education copy/copies are still pending"
WARN_COPIES_PENDING = (
    "{count} education copies are intentionally pending during foundation stage"
)
MSG_CHECKED_EDUCATION_LOCK = "education source lock ({count} source files)"

EDUCATION_VALIDATION_CONSTANTS: dict[str, Any] = {
    "key_entries": KEY_ENTRIES,
    "key_source_path": KEY_SOURCE_PATH,
    "key_copy_set": KEY_COPY_SET,
    "key_source_sha256": KEY_SOURCE_SHA256,
    "key_destination_path": KEY_DESTINATION_PATH,
    "key_destination_sha256": KEY_DESTINATION_SHA256,
    "key_copy_status": KEY_COPY_STATUS,
    "education_entry_compare_keys": EDUCATION_ENTRY_COMPARE_KEYS,
    "status_pending_copy": STATUS_PENDING_COPY,
    "status_verified": STATUS_VERIFIED,
    "err_missing_education_lock": ERR_MISSING_EDUCATION_LOCK,
    "err_education_lock_lacks_entries": ERR_EDUCATION_LOCK_LACKS_ENTRIES,
    "err_education_lock_not_exact": ERR_EDUCATION_LOCK_NOT_EXACT,
    "err_education_lock_drift": ERR_EDUCATION_LOCK_DRIFT,
    "err_education_lock_inconsistent": ERR_EDUCATION_LOCK_INCONSISTENT,
    "err_byte_copy_mismatch": ERR_BYTE_COPY_MISMATCH,
    "err_education_lock_needs_refresh": ERR_EDUCATION_LOCK_NEEDS_REFRESH,
    "err_copies_still_pending": ERR_COPIES_STILL_PENDING,
    "warn_copies_pending": WARN_COPIES_PENDING,
    "msg_checked_education_lock": MSG_CHECKED_EDUCATION_LOCK,
}


# ==============================================================================
# Education Lock Validator Class
# ==============================================================================


class EducationLockValidator:
    """Validates education copy locks and target file synchronisation."""

    def _check_education_entry(
        self,
        repo_root: Path,
        source_path: str,
        expected: dict[str, Any],
        locked: dict[str, Any],
        findings: Findings,
    ) -> bool:
        for key in EDUCATION_ENTRY_COMPARE_KEYS:
            if locked.get(key) != expected[key]:
                findings.error(ERR_EDUCATION_LOCK_DRIFT.format(source_path=source_path, key=key))
        target = absolute_repo_path(repo_root, expected[KEY_DESTINATION_PATH])
        if not target.exists() or not target.is_file():
            if (
                locked.get(KEY_COPY_STATUS) != STATUS_PENDING_COPY
                or locked.get(KEY_DESTINATION_SHA256) is not None
            ):
                findings.error(
                    ERR_EDUCATION_LOCK_INCONSISTENT.format(source_path=source_path)
                )
            return True
        actual_hash = sha256_file(target)
        if actual_hash != expected[KEY_SOURCE_SHA256]:
            findings.error(ERR_BYTE_COPY_MISMATCH.format(source_path=source_path))
        if (
            locked.get(KEY_COPY_STATUS) != STATUS_VERIFIED
            or locked.get(KEY_DESTINATION_SHA256) != actual_hash
        ):
            findings.error(ERR_EDUCATION_LOCK_NEEDS_REFRESH.format(source_path=source_path))
        return False

    def check_education_lock(
        self,
        current: list[dict[str, Any]],
        repo_root: Path,
        contract: dict[str, Any],
        findings: Findings,
        *,
        require_copies: bool,
    ) -> None:
        if not EDUCATION_LOCK_PATH.exists():
            findings.error(ERR_MISSING_EDUCATION_LOCK)
            return
        document = load_json(EDUCATION_LOCK_PATH)
        entries = document.get(KEY_ENTRIES)
        if not isinstance(entries, list):
            findings.error(ERR_EDUCATION_LOCK_LACKS_ENTRIES)
            return
        expected = education_entries(current, repo_root, contract)
        locked_by_source = {
            entry.get(KEY_SOURCE_PATH): entry for entry in entries if isinstance(entry, dict)
        }
        expected_by_source = {entry[KEY_SOURCE_PATH]: entry for entry in expected}
        if set(locked_by_source) != set(expected_by_source):
            findings.error(ERR_EDUCATION_LOCK_NOT_EXACT)
        pending = 0
        for source_path, expected_entry in expected_by_source.items():
            locked = locked_by_source.get(source_path)
            if locked is None:
                continue
            pending += self._check_education_entry(
                repo_root, source_path, expected_entry, locked, findings
            )
        if require_copies and pending:
            findings.error(ERR_COPIES_STILL_PENDING.format(count=pending))
        elif pending:
            findings.warning(WARN_COPIES_PENDING.format(count=pending))
        findings.checked(MSG_CHECKED_EDUCATION_LOCK.format(count=len(expected)))


_DEFAULT_EDUCATION_VALIDATOR = EducationLockValidator()


def check_education_lock(
    current: list[dict[str, Any]],
    repo_root: Path,
    contract: dict[str, Any],
    findings: Findings,
    *,
    require_copies: bool,
) -> None:
    return _DEFAULT_EDUCATION_VALIDATOR.check_education_lock(
        current, repo_root, contract, findings, require_copies=require_copies
    )
