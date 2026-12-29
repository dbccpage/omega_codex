"""Native workflow adapter and its application composition factory."""

import copy
import json
from pathlib import Path
import threading
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from ..domain.workflow_runtime_error import WorkflowRuntimeError
from ..ffi import RustOperadHost


def _load_rust_symbol_game_host():
    try:
        from omega_engine_operating_system.adapters.rust_host.ffi import RustSymbolGameHost
    except ImportError:
        return None
    return RustSymbolGameHost


class NativeWorkflowRuntime:
    def __init__(self, host) -> None:
        self._host = host
        self._lock = threading.RLock()
        self._cache: dict[str, dict] = {}

    def _binary_signature(self) -> str:
        bin_path = (
            getattr(self._host, "_binary", None)
            or getattr(self._host, "_binary_path", None)
            or getattr(self._host, "binary_path", None)
        )
        if bin_path is None:
            return ""
        try:
            st = Path(bin_path).stat()
            return f"{st.st_mtime_ns}:{st.st_size}"
        except OSError:
            return ""

    def validate_graph(self, payload: dict) -> Result[dict, WorkflowRuntimeError]:
        symbol_game_host = _load_rust_symbol_game_host()
        cacheable_types = (
            (symbol_game_host, RustOperadHost) if symbol_game_host is not None else (RustOperadHost,)
        )
        if type(self._host) in cacheable_types:
            try:
                raw_key = json.dumps(
                    payload, sort_keys=True, separators=(",", ":"), allow_nan=False
                )
                cache_key = f"{self._binary_signature()}|{raw_key}"
            except (TypeError, ValueError):
                cache_key = None
            if cache_key is not None:
                with self._lock:
                    if cache_key in self._cache:
                        return Ok(copy.deepcopy(self._cache[cache_key]))
                    result = self._host.invoke_runtime("workflow_graph", payload)
                    if isinstance(result, Err):
                        return Err(WorkflowRuntimeError(result.error.code, result.error.message))
                    self._cache[cache_key] = copy.deepcopy(result.value)
                    return Ok(copy.deepcopy(self._cache[cache_key]))
        result = self._host.invoke_runtime("workflow_graph", payload)
        if isinstance(result, Err):
            return Err(WorkflowRuntimeError(result.error.code, result.error.message))
        return result


def build_workflow_validator(host=None):
    from ..application.queries.validate_workflows import ValidateWorkflowsHandler

    return ValidateWorkflowsHandler(
        NativeWorkflowRuntime(host if host is not None else RustSymbolGameHost())
    )

