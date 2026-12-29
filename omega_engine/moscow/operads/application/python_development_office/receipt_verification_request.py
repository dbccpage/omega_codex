from __future__ import annotations

import fnmatch
import re
from dataclasses import dataclass
from datetime import datetime, timedelta, timezone
from pathlib import PurePosixPath
from omega_engine.moscow.operads.domain.python_development_office.quality_inventory import (
    FileQualityRecord,
    QualityFinding,
    TestTierEvidence,
    TestTierRule,
)
from omega_engine.moscow.operads.domain.python_development_office.test_execution_receipt import (
    TestExecutionReceipt,
)
from .test_receipt_verification_support import (
    _PYTHON_312,
    _WINDOWS_ABSOLUTE,
    _duplicates,
    _evidence,
    _evidence_from_receipt,
    _finding_code,
    _matches_any,
    _mutation_errors,
    _receipt_errors,
    _target_errors,
    _unknown_tier_findings,
    _verified_status,
    _verify_declared_tiers,
    _verify_tier,
    verify_test_execution_receipts,
)


@dataclass(frozen=True)
class ReceiptVerificationRequest:
    """Complete immutable input to test receipt verification."""

    rules: tuple[TestTierRule, ...]
    files: tuple[FileQualityRecord, ...]
    receipts: tuple[TestExecutionReceipt, ...]
    source_sha256: str
    policy_sha256: str
    now: datetime
    max_age_hours: int
