#!/usr/bin/env python3
"""Domain Entities for the operad Bounded Context.

AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Optional, Sequence

from omega_engine_operations.domain.rop.result import Err, Ok, Result
from omega_engine.moscow.operads.domain.ddc_execution.enums import MorphismExecutionStatus
from omega_engine.moscow.operads.domain.ddc_execution.errors import ArityMismatchError
from omega_engine.moscow.operads.domain.ddc_execution.evaluation_outcome import EvaluationOutcome
from omega_engine.moscow.operads.domain.ddc_execution.input_snapshot import InputSnapshot
from omega_engine.moscow.operads.domain.ddc_execution.operad_domain_error import OperadDomainError
from omega_engine.moscow.operads.domain.ddc_execution.trace_error import TraceError
from omega_engine.moscow.operads.domain.ddc_execution.trace_execution import make_execution_record
from omega_engine.moscow.operads.domain.ddc_execution.value_objects import (
    ExecutionRunRecord,
    OperadOperation,
)


class OperadMorphism:
    """Entity representing the runtime invocation lifecycle of an operad morphism."""

    def __init__(self, operation: OperadOperation) -> None:
        self.operation = operation
        self.status = MorphismExecutionStatus.SUCCESS
        self.last_run_record: Optional[ExecutionRunRecord] = None

    def validate_inputs(self, inputs: Sequence[str]) -> Result[None, OperadDomainError]:
        """Verify inputs against operation arity."""
        if (
            not isinstance(inputs, Sequence)
            or isinstance(inputs, (str, bytes))
            or any(type(item) is not str for item in inputs)
        ):
            return Err(TraceError("INPUT_SNAPSHOT_INVALID", "Inputs must be text labels"))
        if len(inputs) != self.operation.arity:
            return Err(
                ArityMismatchError(
                    self.operation.skill_id,
                    self.operation.arity,
                    len(inputs),
                )
            )
        return Ok(None)

    def complete_run(
        self,
        inputs: Sequence[str],
        output_path: str,
        output_sha256: str,
        residual_before: float,
        residual_after: float,
        findings_count: int,
        *,
        timestamp: str,
    ) -> Result[ExecutionRunRecord, OperadDomainError]:
        """Finalize run measurements and build an immutable record."""
        valid = self.validate_inputs(inputs)
        if isinstance(valid, Err):
            return valid
        observed = EvaluationOutcome(
            residual_before, residual_after, output_path, output_sha256, findings_count
        )
        validated = make_execution_record(
            self.operation,
            tuple(InputSnapshot(label, b"") for label in inputs),
            observed,
            timestamp,
        )
        if isinstance(validated, Err):
            return validated
        record = validated.value
        self.last_run_record = record
        self.status = (
            MorphismExecutionStatus.CONTRACTIVE_PASS
            if record.contractive
            else MorphismExecutionStatus.NEUTRAL_PASS
        )
        return Ok(record)
