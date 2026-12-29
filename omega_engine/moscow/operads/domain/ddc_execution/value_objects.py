from __future__ import annotations

"""Domain Value Objects for the operad Bounded Context.

Enforces exact-type equality (RULE_VO_EXACT_TYPE_EQUALITY_001) and immutability.
AuthorityEffect: None.
"""
from dataclasses import dataclass
from .colour_signature import ColourSignature
from .operad_operation import OperadOperation
from .artifact_output import ArtifactOutput
from .execution_run_record import ExecutionRunRecord
from .evidence_trace_report import EvidenceTraceReport
