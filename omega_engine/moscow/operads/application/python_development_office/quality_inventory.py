from __future__ import annotations

"""Application service for the versioned Python quality inventory."""
import ast
import fnmatch
import hashlib
import re
from dataclasses import dataclass
from pathlib import Path, PurePosixPath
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
from .quality_inventory_support import _CONTROL_NODES
from .quality_inventory_support import _C901_VALUE
from .quality_inventory_support import _matches
from .quality_inventory_support import _argument_count
from .quality_inventory_support import _max_control_depth
from .quality_inventory_support import _function_name
from .quality_inventory_support import _function_metrics
from .quality_inventory_dependencies import QualityInventoryDependencies
from .python_quality_inventory_gate import PythonQualityInventoryGate
from .quality_inventory_support import _c901_actual
from .quality_inventory_support import _source_inventory_digest
