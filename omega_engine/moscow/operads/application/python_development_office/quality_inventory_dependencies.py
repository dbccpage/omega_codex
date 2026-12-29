from __future__ import annotations

import ast
import fnmatch
import hashlib
import re
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
from ...domain.path_resolution_port import PathResolutionPort
from omega_engine.moscow.operads.application.python_development_office.test_receipt_verification import (
    ReceiptVerificationRequest,
    verify_test_execution_receipts,
)
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.python_development_office.quality_errors import (
    QualityInventoryExecutionError,
)
from omega_engine.moscow.operads.domain.python_development_office.quality_inventory import (
    FileQualityRecord,
    FunctionMetrics,
    PythonQualityPolicy,
    QualityFinding,
    QualityInventoryReceipt,
    TestTierEvidence,
)
from omega_engine.moscow.operads.domain.python_development_office.quality_ports import (
    ComplexityAnalyzer,
    PythonInventoryRepository,
    TestExecutionReceiptRepository,
    UtcClock,
)
from .quality_inventory_support import (
    _C901_VALUE,
    _CONTROL_NODES,
    _argument_count,
    _c901_actual,
    _function_metrics,
    _function_name,
    _matches,
    _max_control_depth,
    _source_inventory_digest,
)


@dataclass(frozen=True)
class QualityInventoryDependencies:
    """Injected policy and outer-layer ports for the inventory use case."""

    paths: PathResolutionPort
    project_root: Path
    policy: PythonQualityPolicy
    policy_bytes: bytes
    sources: PythonInventoryRepository
    complexity: ComplexityAnalyzer
    execution_receipts: TestExecutionReceiptRepository
    clock: UtcClock
