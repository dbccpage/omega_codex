"""Separated operand representations in OEWAS V3.

Re-exports the operand value objects from their dedicated modules:
- InstructionOperand -> .instruction_operand
- ArtifactOperandRef -> .artifact_operand_ref
- ResidualPackageSpan -> .residual_package_span
"""

from __future__ import annotations

from .artifact_operand_ref import ArtifactOperandRef
from .instruction_operand import InstructionOperand
from .residual_package_span import ResidualPackageSpan

__all__ = [
    "ArtifactOperandRef",
    "InstructionOperand",
    "ResidualPackageSpan",
]
