"""One-use, process-bound execution grant issued only after fresh reservation."""

import os
import threading
from typing import NoReturn
from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.trace_codec import digest
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.domain.ddc_execution.trace_request import TraceRequest


class ExecutionGrant:
    def __init__(self, request: TraceRequest, request_digest: str, secret: bytes) -> None:
        self.request = request
        self.request_digest = request_digest
        self.secret_digest = digest(secret)
        self._pid = os.getpid()
        self._guard = threading.Lock()
        self._consumed = False

    def __copy__(self) -> "ExecutionGrant":
        return self

    def __deepcopy__(self, memo: dict[int, object]) -> "ExecutionGrant":
        memo[id(self)] = self
        return self

    def __reduce_ex__(self, protocol: int) -> NoReturn:
        raise TypeError("Execution grants cannot be serialized")

    def consume(self) -> Result[None, TraceError]:
        if os.getpid() != self._pid:
            return Err(
                TraceError(
                    "EXECUTION_GRANT_INVALID", "An execution grant cannot cross a process boundary"
                )
            )
        with self._guard:
            if self._consumed:
                return Err(
                    TraceError("EXECUTION_GRANT_USED", "Execution grant has already been consumed")
                )
            self._consumed = True
        return Ok(None)

    def verify_completion(self) -> Result[None, TraceError]:
        if os.getpid() != self._pid or not self._consumed:
            return Err(
                TraceError(
                    "EXECUTION_GRANT_INVALID", "Completion requires the original consumed grant"
                )
            )
        return Ok(None)
