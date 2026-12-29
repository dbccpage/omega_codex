#!/usr/bin/env python3
"""Execution and parser ports; implementations own all external effects.

Defines cohesive protocols with explicit contracts for invocation, custody,
trace ledger persistence, and receipt storage.
"""

from __future__ import annotations

from .artifact_custody_port import ArtifactCustodyPort
from .artifact_verification_result import ArtifactVerificationResult
from .artifact_verification_status import ArtifactVerificationStatus
from .ddc_receipt_storage_port import DdcReceiptStoragePort
from .ddc_tape_parser_port import DdcTapeParserPort
from .morphism_evaluator_port import MorphismEvaluatorPort
from .operad_registry_port import OperadRegistryPort
from .trace_commit_result import TraceCommitResult
from .trace_commit_status import TraceCommitStatus
from .trace_storage_port import TraceStoragePort

__all__ = [
    "TraceCommitStatus",
    "TraceCommitResult",
    "ArtifactVerificationStatus",
    "ArtifactVerificationResult",
    "OperadRegistryPort",
    "TraceStoragePort",
    "MorphismEvaluatorPort",
    "ArtifactCustodyPort",
    "DdcTapeParserPort",
    "DdcReceiptStoragePort",
]
