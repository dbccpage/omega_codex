from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from .file_quality_record import FileQualityRecord
from .quality_finding import QualityFinding
from .test_tier_evidence import TestTierEvidence


@dataclass(frozen=True)
class QualityInventoryReceipt:
    """Fail-closed result of a bounded static inventory run."""

    policy_version: str
    policy_sha256: str
    source_sha256: str
    target: str
    status: str
    files: tuple[FileQualityRecord, ...]
    findings: tuple[QualityFinding, ...]
    test_tiers: tuple[TestTierEvidence, ...]
    unresolved_obligations: tuple[str, ...]
    authority_effect: str = "None"
    schema: str = "omega.python_quality_inventory.v1"
    claim_ceiling: str = "Static structure plus execution-receipt consistency only; this receipt does not certify semantic DDD or behavioral coverage, authenticate command execution, or prove production readiness."
