"""Pure validation of evaluator observations into the existing report schema."""

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from .evaluation_outcome import EvaluationOutcome
from .execution_run_record import ExecutionRunRecord
from .operad_operation import OperadOperation
from .input_snapshot import InputSnapshot
from .trace_codec import _finite, _row, run_record
from .trace_error import TraceError


def make_execution_record(
    operation: OperadOperation,
    inputs: tuple[InputSnapshot, ...],
    observed: EvaluationOutcome,
    timestamp: str,
) -> Result[ExecutionRunRecord, TraceError]:
    if type(observed) is not EvaluationOutcome:
        return Err(
            TraceError(
                "EVALUATOR_CONTRACT_VIOLATION", "Evaluator returned the wrong observation type"
            )
        )
    before, after = observed.residual_before, observed.residual_after
    if not _finite(before) or not _finite(after) or type(observed.findings_count) is not int:
        return Err(
            TraceError(
                "EVALUATOR_CONTRACT_VIOLATION",
                "Evaluator residuals must be finite and findings an integer",
            )
        )
    row = {
        "timestamp": timestamp,
        "skill_name": operation.skill_id,
        "source_colours": list(operation.signature.source_colours),
        "target_colour": operation.signature.target_colour,
        "inputs": [item.label for item in inputs],
        "output": {"path": observed.output_path, "sha256": observed.output_sha256},
        "residual_before": before,
        "residual_after": after,
        "residual_delta": after - before,
        "contractive": after < before and observed.findings_count == 0,
        "findings_count": observed.findings_count,
    }
    signature = (
        f"({', '.join(operation.signature.source_colours)}) -> {operation.signature.target_colour}"
    )
    try:
        _row(row, operation.skill_id, signature)
        return Ok(run_record(row))
    except TraceError as exc:
        return Err(TraceError("EVALUATOR_CONTRACT_VIOLATION", exc.detail))
