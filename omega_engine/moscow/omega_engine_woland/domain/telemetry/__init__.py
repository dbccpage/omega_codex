"""telemetry package
=================

Fable 5.5 AST dependency fault tracing, unified diff telemetry, and MCTS state recovery.

Governing Epic: EPIC-OE-WOLAND-004
AuthorityEffect: None.
"""

from __future__ import annotations

import importlib
from typing import TYPE_CHECKING, Any

if TYPE_CHECKING:
    from omega_engine_woland.domain.telemetry.ast_fault_tracer import AstFaultReport, trace_ast_faults
    from omega_engine_woland.domain.telemetry.diff_telemetry import DiffTelemetryRecord, compute_dense_diff_telemetry
    from omega_engine_woland.domain.telemetry.state_graph_recovery import MctsStateGraph, StateNode

__all__ = ['AstFaultReport', 'DiffTelemetryRecord', 'MctsStateGraph', 'StateNode', 'compute_dense_diff_telemetry', 'trace_ast_faults']

_LAZY_IMPORTS: dict[str, tuple[str, str]] = {
    'AstFaultReport': ('omega_engine_woland.domain.telemetry.ast_fault_tracer', 'AstFaultReport'),
    'trace_ast_faults': ('omega_engine_woland.domain.telemetry.ast_fault_tracer', 'trace_ast_faults'),
    'DiffTelemetryRecord': ('omega_engine_woland.domain.telemetry.diff_telemetry', 'DiffTelemetryRecord'),
    'compute_dense_diff_telemetry': ('omega_engine_woland.domain.telemetry.diff_telemetry', 'compute_dense_diff_telemetry'),
    'MctsStateGraph': ('omega_engine_woland.domain.telemetry.state_graph_recovery', 'MctsStateGraph'),
    'StateNode': ('omega_engine_woland.domain.telemetry.state_graph_recovery', 'StateNode'),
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
