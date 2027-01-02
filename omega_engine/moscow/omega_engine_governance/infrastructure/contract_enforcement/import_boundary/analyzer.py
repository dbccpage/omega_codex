"""Composed bounded abstract interpreter."""

from __future__ import annotations

from .control_flow import ControlFlowAnalysis
from .expressions import ExpressionAnalysis
from .sensitive_calls import SensitiveCallAnalysis


class ImportBoundaryAnalyzer(
    ControlFlowAnalysis,
    ExpressionAnalysis,
    SensitiveCallAnalysis,
):
    """Analyze one parsed Python module without importing or executing it."""
