#!/usr/bin/env python3
"""Domain Entity representing the invocation identity and lifecycle of an operad morphism run.

AuthorityEffect: None.
"""

from __future__ import annotations

import hashlib
import math
from enum import Enum
from typing import Optional, Sequence

from omega_engine.moscow.operads.domain.ddc_execution.enums import MorphismExecutionStatus
from omega_engine.moscow.operads.domain.ddc_execution.errors import ArityMismatchError
from omega_engine.moscow.operads.domain.ddc_execution.morphism_invocation_state import (
    MorphismInvocationState,
)
from omega_engine.moscow.operads.domain.ddc_execution.value_objects import (
    ArtifactOutput,
    ExecutionRunRecord,
    OperadOperation,
)


def derive_invocation_id(
    skill_id: str,
    timestamp: str,
    output_sha256: str,
    inputs: Sequence[str],
) -> str:
    """Deterministically derive an invocation identity when none is supplied by caller."""
    seed = f"{skill_id}:{timestamp}:{output_sha256}:{','.join(inputs)}"
    return hashlib.sha256(seed.encode("utf-8")).hexdigest()[:16]


class OperadMorphismRun:
    """Entity representing the runtime invocation identity and lifecycle of an operad morphism run."""

    def __init__(
        self,
        operation: OperadOperation,
        *,
        invocation_id: Optional[str] = None,
    ) -> None:
        self.operation = operation
        self.invocation_id = invocation_id
        self.lifecycle = MorphismInvocationState.INITIALIZED
        self.status = MorphismExecutionStatus.SUCCESS
        self.last_run_record: Optional[ExecutionRunRecord] = None

    @property
    def is_terminal(self) -> bool:
        """True if the invocation has reached a terminal lifecycle state."""
        return self.lifecycle in (
            MorphismInvocationState.COMPLETED,
            MorphismInvocationState.REFUSED,
            MorphismInvocationState.FAILED,
        )

    def validate_inputs(self, inputs: Sequence[str]) -> None:
        """Verify inputs against operation arity and advance lifecycle."""
        if len(inputs) != self.operation.arity:
            self.lifecycle = MorphismInvocationState.REFUSED
            self.status = MorphismExecutionStatus.REFUSED
            raise ArityMismatchError(
                self.operation.skill_id,
                self.operation.arity,
                len(inputs),
            )
        self.lifecycle = MorphismInvocationState.INPUTS_VALIDATED

    def mark_refused(self, reason: str = "") -> None:
        """Record explicit refusal lifecycle transition."""
        self.lifecycle = MorphismInvocationState.REFUSED
        self.status = MorphismExecutionStatus.REFUSED

    def mark_failed(self, reason: str = "") -> None:
        """Record operational failure lifecycle transition."""
        self.lifecycle = MorphismInvocationState.FAILED
        self.status = MorphismExecutionStatus.FAILED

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
        invocation_id: Optional[str] = None,
    ) -> ExecutionRunRecord:
        """Finalize run measurements, bind invocation identity, and seal immutable record."""
        if not all(
            type(value) in (int, float) and math.isfinite(value) and value >= 0
            for value in (residual_before, residual_after)
        ):
            self.mark_failed("residual measurements must be finite and nonnegative")
            raise ValueError("residual measurements must be finite and nonnegative")
        if type(findings_count) is not int or findings_count < 0:
            self.mark_failed("findings_count must be a nonnegative integer")
            raise ValueError("findings_count must be a nonnegative integer")

        effective_id = invocation_id or self.invocation_id or derive_invocation_id(
            self.operation.skill_id,
            timestamp,
            output_sha256,
            inputs,
        )
        self.invocation_id = effective_id

        delta = residual_after - residual_before
        is_contractive = residual_after < residual_before and findings_count == 0

        record = ExecutionRunRecord(
            timestamp=timestamp,
            skill_name=self.operation.skill_id,
            source_colours=self.operation.signature.source_colours,
            target_colour=self.operation.signature.target_colour,
            inputs=tuple(inputs),
            output=ArtifactOutput(path=output_path, sha256=output_sha256),
            residual_before=residual_before,
            residual_after=residual_after,
            residual_delta=delta,
            contractive=is_contractive,
            findings_count=findings_count,
        )
        self.last_run_record = record
        self.lifecycle = MorphismInvocationState.COMPLETED
        self.status = (
            MorphismExecutionStatus.CONTRACTIVE_PASS
            if is_contractive
            else MorphismExecutionStatus.NEUTRAL_PASS
        )
        return record


# Backward-compatible alias for callers expecting OperadMorphism
OperadMorphism = OperadMorphismRun
