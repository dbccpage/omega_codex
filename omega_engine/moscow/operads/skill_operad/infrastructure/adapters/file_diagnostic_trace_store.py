"""Atomic diagnostic arrays; mirrored report/control paths are reserved."""

import json
import os
import tempfile
from pathlib import Path
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ...domain.diagnostic_trace_error import DiagnosticTraceError
from ...domain.evidence import DiagnosticObservation
from ...domain.ports import FileLockPort
from .diagnostic_paths import diagnostic_destination


class FileDiagnosticTraceStore:
    def __init__(self, trace_path: Path, lock_path: Path, lock_port: FileLockPort) -> None:
        self.trace_path = trace_path
        self.lock_path = lock_path
        self.lock_port = lock_port

    def record(self, observation: DiagnosticObservation) -> Result[None, DiagnosticTraceError]:
        from omega_engine.moscow.operads.domain.ddc_execution.trace_contract import is_trace_runtime_name

        if is_trace_runtime_name(self.trace_path.name) or is_trace_runtime_name(
            self.lock_path.name
        ):
            return Err(
                DiagnosticTraceError(
                    "TRACE_NAMESPACE_RESERVED",
                    "Diagnostic arrays cannot target mirrored trace files",
                )
            )
        temporary = None
        try:
            for path in (self.trace_path, self.lock_path):
                checked = diagnostic_destination(path)
                if checked.is_err:
                    return Err(checked.error)
            with self.lock_port(self.lock_path):
                checked = diagnostic_destination(self.trace_path)
                if checked.is_err:
                    return Err(checked.error)
                records = (
                    json.loads(self.trace_path.read_text(encoding="utf-8"))
                    if self.trace_path.exists()
                    else []
                )
                if type(records) is not list or any(type(row) is not dict for row in records):
                    return Err(
                        DiagnosticTraceError(
                            "DIAGNOSTIC_TRACE_INVALID", "trace must be a JSON array of objects"
                        )
                    )
                record = {
                    "skill_id": observation.skill_id,
                    "run_id": observation.run_id,
                    "phi_before": observation.phi_before,
                    "phi_after": observation.phi_after,
                    "delta_phi": observation.delta_phi,
                    "authority_effect": "None",
                }
                for previous in records:
                    if (previous.get("skill_id"), previous.get("run_id")) == (
                        observation.skill_id,
                        observation.run_id,
                    ):
                        if previous == record:
                            return Ok(None)
                        return Err(
                            DiagnosticTraceError(
                                "DIAGNOSTIC_TRACE_CONFLICT",
                                "run identity already has another observation",
                            )
                        )
                encoded = json.dumps([*records, record], indent=2, allow_nan=False).encode("utf-8")
                with tempfile.NamedTemporaryFile(
                    dir=self.trace_path.parent, delete=False
                ) as stream:
                    temporary = Path(stream.name)
                    stream.write(encoded)
                    stream.flush()
                    os.fsync(stream.fileno())
                os.replace(temporary, self.trace_path)
                temporary = None
            return Ok(None)
        except (OSError, ValueError, UnicodeError) as exc:
            return Err(DiagnosticTraceError("DIAGNOSTIC_TRACE_INVALID", str(exc)))
        finally:
            if temporary is not None:
                try:
                    temporary.unlink(missing_ok=True)
                except OSError:
                    pass
