"""Operad Bounded Context Domain Layer.

AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine.moscow.operads.domain.ddc_execution.constants import ADMITTED_FINITE_COLOURS, EVIDENCE_TRACE_SCHEMA, REQUIRED_CONTRACTIVE_RUNS
    from omega_engine.moscow.operads.domain.ddc_execution.entities import (
        MorphismInvocationState,
        OperadMorphism,
        OperadMorphismRun,
    )
    from omega_engine.moscow.operads.domain.ddc_execution.enums import MorphismExecutionStatus, OperadColour, ResidualEffect
    from omega_engine.moscow.operads.domain.ddc_execution.errors import ArityMismatchError, ColourMismatchError, OperadDomainError, PermissionDeniedError, ResidualHonestyError, TraceLedgerStorageError, UnknownMorphismError
    from omega_engine.moscow.operads.domain.ddc_execution.protocols import (
        ArtifactCustodyPort,
        DdcReceiptStoragePort,
        DdcTapeParserPort,
        MorphismEvaluatorPort,
        OperadRegistryPort,
        TraceCommitResult,
        TraceCommitStatus,
        TraceStoragePort,
    )
    from omega_engine.moscow.operads.domain.ddc_execution.value_objects import ArtifactOutput, ColourSignature, EvidenceTraceReport, ExecutionRunRecord, OperadOperation

__all__ = [
    'ADMITTED_FINITE_COLOURS',
    'EVIDENCE_TRACE_SCHEMA',
    'REQUIRED_CONTRACTIVE_RUNS',
    'OperadMorphism',
    'OperadMorphismRun',
    'MorphismInvocationState',
    'MorphismExecutionStatus',
    'OperadColour',
    'ResidualEffect',
    'ArityMismatchError',
    'ColourMismatchError',
    'OperadDomainError',
    'PermissionDeniedError',
    'ResidualHonestyError',
    'TraceLedgerStorageError',
    'UnknownMorphismError',
    'ArtifactCustodyPort',
    'DdcReceiptStoragePort',
    'DdcTapeParserPort',
    'MorphismEvaluatorPort',
    'OperadRegistryPort',
    'TraceCommitResult',
    'TraceCommitStatus',
    'TraceStoragePort',
    'ArtifactOutput',
    'ColourSignature',
    'EvidenceTraceReport',
    'ExecutionRunRecord',
    'OperadOperation',
]

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'ADMITTED_FINITE_COLOURS': ('omega_engine.moscow.operads.domain.ddc_execution.constants', 'ADMITTED_FINITE_COLOURS'),
    'EVIDENCE_TRACE_SCHEMA': ('omega_engine.moscow.operads.domain.ddc_execution.constants', 'EVIDENCE_TRACE_SCHEMA'),
    'REQUIRED_CONTRACTIVE_RUNS': ('omega_engine.moscow.operads.domain.ddc_execution.constants', 'REQUIRED_CONTRACTIVE_RUNS'),
    'OperadMorphism': ('omega_engine.moscow.operads.domain.ddc_execution.morphism_run', 'OperadMorphism'),
    'OperadMorphismRun': ('omega_engine.moscow.operads.domain.ddc_execution.morphism_run', 'OperadMorphismRun'),
    'MorphismInvocationState': ('omega_engine.moscow.operads.domain.ddc_execution.morphism_run', 'MorphismInvocationState'),
    'MorphismExecutionStatus': ('omega_engine.moscow.operads.domain.ddc_execution.enums', 'MorphismExecutionStatus'),
    'OperadColour': ('omega_engine.moscow.operads.domain.ddc_execution.enums', 'OperadColour'),
    'ResidualEffect': ('omega_engine.moscow.operads.domain.ddc_execution.enums', 'ResidualEffect'),
    'ArityMismatchError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'ArityMismatchError'),
    'ColourMismatchError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'ColourMismatchError'),
    'OperadDomainError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'OperadDomainError'),
    'PermissionDeniedError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'PermissionDeniedError'),
    'ResidualHonestyError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'ResidualHonestyError'),
    'TraceLedgerStorageError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'TraceLedgerStorageError'),
    'UnknownMorphismError': ('omega_engine.moscow.operads.domain.ddc_execution.errors', 'UnknownMorphismError'),
    'ArtifactCustodyPort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'ArtifactCustodyPort'),
    'DdcReceiptStoragePort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'DdcReceiptStoragePort'),
    'DdcTapeParserPort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'DdcTapeParserPort'),
    'MorphismEvaluatorPort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'MorphismEvaluatorPort'),
    'OperadRegistryPort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'OperadRegistryPort'),
    'TraceCommitResult': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'TraceCommitResult'),
    'TraceCommitStatus': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'TraceCommitStatus'),
    'TraceStoragePort': ('omega_engine.moscow.operads.domain.ddc_execution.execution_ports', 'TraceStoragePort'),
    'ArtifactOutput': ('omega_engine.moscow.operads.domain.ddc_execution.value_objects', 'ArtifactOutput'),
    'ColourSignature': ('omega_engine.moscow.operads.domain.ddc_execution.value_objects', 'ColourSignature'),
    'EvidenceTraceReport': ('omega_engine.moscow.operads.domain.ddc_execution.value_objects', 'EvidenceTraceReport'),
    'ExecutionRunRecord': ('omega_engine.moscow.operads.domain.ddc_execution.value_objects', 'ExecutionRunRecord'),
    'OperadOperation': ('omega_engine.moscow.operads.domain.ddc_execution.value_objects', 'OperadOperation'),
}


def __getattr__(name: str) -> Any:
    target = _LAZY_IMPORTS.get(name)
    if target is not None:
        mod_name, attr_name = target
        mod = importlib.import_module(mod_name, __name__)
        val = getattr(mod, attr_name)
        globals()[name] = val
        return val
    raise AttributeError(f"module {__name__!r} has no attribute {name!r}")


def __dir__() -> list[str]:
    return sorted(set(globals()) | set(__all__))
