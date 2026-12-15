"""Explicitly declared instruction clause value object."""

from __future__ import annotations

from dataclasses import dataclass
from typing import Tuple

from ..errors import DomainInvariantError
from .byte_span import SourceByteSpan
from .identifier import OperandId


@dataclass(frozen=True, slots=True)
class InstructionOperand:
    """Instruction-definition value object representing an explicitly declared instruction clause."""

    operand_id: OperandId
    kind: str
    instruction_body: str
    span: SourceByteSpan
    dependencies: Tuple[OperandId, ...] = ()
    emitted_observations: Tuple[str, ...] = ()

    def __post_init__(self) -> None:
        if not isinstance(self.operand_id, OperandId):
            raise TypeError(f"operand_id must be OperandId, got {type(self.operand_id).__name__}")
        if not isinstance(self.kind, str) or isinstance(self.kind, bool):
            raise TypeError(f"kind must be a string, got {type(self.kind).__name__}")
        stripped_kind = self.kind.strip()
        if not stripped_kind:
            raise DomainInvariantError(
                code="EMPTY_INSTRUCTION_KIND",
                message="kind must be a non-empty string",
                locus="InstructionOperand.__post_init__",
            )
        if len(stripped_kind) > 512:
            raise DomainInvariantError(
                code="INSTRUCTION_KIND_TOO_LONG",
                message="kind exceeds maximum length of 512 characters",
                locus="InstructionOperand.__post_init__",
            )
        object.__setattr__(self, "kind", stripped_kind)

        if not isinstance(self.instruction_body, str) or isinstance(self.instruction_body, bool):
            raise TypeError(f"instruction_body must be a string, got {type(self.instruction_body).__name__}")

        if not isinstance(self.span, SourceByteSpan):
            raise TypeError(f"span must be SourceByteSpan, got {type(self.span).__name__}")

        if not isinstance(self.dependencies, (tuple, list)):
            raise TypeError(f"dependencies must be a tuple or list of OperandId, got {type(self.dependencies).__name__}")
        for i, dep in enumerate(self.dependencies):
            if not isinstance(dep, OperandId):
                raise TypeError(f"dependencies[{i}] must be OperandId, got {type(dep).__name__}")
        object.__setattr__(self, "dependencies", tuple(self.dependencies))

        if not isinstance(self.emitted_observations, (tuple, list)):
            raise TypeError(f"emitted_observations must be a tuple or list of str, got {type(self.emitted_observations).__name__}")
        for i, obs in enumerate(self.emitted_observations):
            if not isinstance(obs, str) or isinstance(obs, bool):
                raise TypeError(f"emitted_observations[{i}] must be a string, got {type(obs).__name__}")
            if not obs.strip():
                raise DomainInvariantError(
                    code="EMPTY_OBSERVATION",
                    message=f"emitted_observations[{i}] must be a non-empty string",
                    locus="InstructionOperand.__post_init__",
                )
        object.__setattr__(self, "emitted_observations", tuple(self.emitted_observations))

    def __eq__(self, other: object) -> bool:
        if type(self) is not type(other):
            return False
        return (
            self.operand_id == other.operand_id
            and self.kind == other.kind
            and self.instruction_body == other.instruction_body
            and self.span == other.span
            and self.dependencies == other.dependencies
            and self.emitted_observations == other.emitted_observations
        )

    def __hash__(self) -> int:
        return hash((
            type(self),
            self.operand_id,
            self.kind,
            self.instruction_body,
            self.span,
            self.dependencies,
            self.emitted_observations,
        ))
