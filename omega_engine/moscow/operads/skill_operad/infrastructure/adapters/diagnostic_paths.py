"""Reject reserved and linked destinations before a diagnostic writer opens them."""

from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import is_trace_runtime_name
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.infrastructure.ddc_execution.trace_files import guard_path
from ...domain.diagnostic_trace_error import DiagnosticTraceError


def diagnostic_destination(path: Path) -> Result[Path, DiagnosticTraceError]:
    if is_trace_runtime_name(path.name):
        return Err(
            DiagnosticTraceError(
                "TRACE_NAMESPACE_RESERVED", "Diagnostic data cannot target mirrored trace files"
            )
        )
    try:
        absolute = path.absolute()
        guard_path(Path(absolute.anchor), absolute, parent_required=False)
        return Ok(absolute)
    except TraceError as exc:
        return Err(DiagnosticTraceError(exc.code, exc.message))
    except (OSError, ValueError) as exc:
        return Err(DiagnosticTraceError("DIAGNOSTIC_TRACE_INVALID", str(exc)))
