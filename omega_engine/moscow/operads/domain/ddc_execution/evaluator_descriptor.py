"""Declared evaluator identity and bounded observation contract."""

from dataclasses import asdict, dataclass
import re

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .trace_contract import ROW_LIMIT
from .trace_error import TraceError


@dataclass(frozen=True)
class EvaluatorDescriptor:
    implementation_digest: str
    configuration_digest: str
    source_digest: str
    input_kind: str = "text"
    history_mode: str = "independent"
    max_input_bytes: int = 1024 * 1024
    max_run_bytes: int = ROW_LIMIT
    max_output_path_bytes: int = 4096

    def validate(self) -> Result["EvaluatorDescriptor", TraceError]:
        digests = (self.implementation_digest, self.configuration_digest, self.source_digest)
        if any(
            type(d) is not str or re.fullmatch(r"sha256:[0-9a-f]{64}", d) is None for d in digests
        ):
            return Err(
                TraceError(
                    "EVALUATOR_BINDING_INVALID",
                    "Evaluator digests must be canonical SHA-256 values",
                )
            )
        if self.input_kind not in ("text", "file") or self.history_mode not in (
            "independent",
            "pinned",
        ):
            return Err(TraceError("EVALUATOR_BINDING_INVALID", "Unknown input or history policy"))
        limits = (
            (self.max_input_bytes, 1024 * 1024),
            (self.max_run_bytes, ROW_LIMIT),
            (self.max_output_path_bytes, 4096),
        )
        if any(type(n) is not int or not 1 <= n <= maximum for n, maximum in limits):
            return Err(TraceError("EVALUATOR_BINDING_INVALID", "Evaluator size limits are invalid"))
        return Ok(self)

    def to_dict(self) -> dict:
        return asdict(self)
