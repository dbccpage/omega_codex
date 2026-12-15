from __future__ import annotations
from dataclasses import dataclass, field
from fractions import Fraction
from typing import Any, Mapping
from .planar_substitution import OperadOperation, SubstitutionError
from .planar_substitution import substitute as _substitute
from .workflow_graph_support import (
    REQUIRED_WORKFLOW_KEYS,
    _pipeline_step,
    _require_keys,
    unknown_operations,
    validate_workflow,
)
from .workflow_finding import WorkflowFinding


@dataclass(frozen=True, slots=True)
class WorkflowReport:
    """What a workflow declared, what it composes to, and what is wrong."""

    workflow_id: str
    declared: OperadOperation
    composed: OperadOperation | None
    findings: tuple[WorkflowFinding, ...] = field(default=())

    @property
    def is_valid(self) -> bool:
        return not self.findings

    @property
    def signature_matches(self) -> bool:
        """Whether the composition needs exactly what the workflow declared.

        The target colour is compared too, but it is preserved by substitution
        and so can never differ -- the inputs are what actually varies, and what
        a caller would be short of if the pipeline grew a port.
        """
        if self.composed is None:
            return False
        return (
            self.composed.source_colours == self.declared.source_colours
            and self.composed.target_colour == self.declared.target_colour
        )
