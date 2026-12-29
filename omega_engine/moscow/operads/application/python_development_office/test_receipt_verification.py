from __future__ import annotations

"""Pure verification of source-bound Python test execution receipts."""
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
from .test_receipt_verification_support import _PYTHON_312
from .test_receipt_verification_support import _WINDOWS_ABSOLUTE
from .receipt_verification_request import ReceiptVerificationRequest
from ._receipt_binding import _ReceiptBinding
from .test_receipt_verification_support import verify_test_execution_receipts
from .test_receipt_verification_support import _verify_declared_tiers
from .test_receipt_verification_support import _unknown_tier_findings
from .test_receipt_verification_support import _verify_tier
from .test_receipt_verification_support import _receipt_errors
from .test_receipt_verification_support import _target_errors
from .test_receipt_verification_support import _mutation_errors
from .test_receipt_verification_support import _evidence
from .test_receipt_verification_support import _evidence_from_receipt
from .test_receipt_verification_support import _verified_status
from .test_receipt_verification_support import _finding_code
from .test_receipt_verification_support import _duplicates
from .test_receipt_verification_support import _matches_any
