"""Evaluate Woland Tribunal Gates Use Case.

Zero infrastructure imports; depends strictly on domain ports, aggregates, and value objects.
AuthorityEffect: None.
"""

from __future__ import annotations

from typing import Any, Dict, Union

from ..domain.contracts.gates import GateReceipt
from ..domain.ports.pfp_ports import PfpGateEvaluatorPort
from ..domain.shared_kernel.result import DomainError, RefusalCode, Result
from ..domain.value_objects.identifiers import PilotId, RequestId


class EvaluateWolandGatesUseCase:
    """Evaluates candidate proposals and pilots against the Woland Tribunal 13 gates."""

    def __init__(self, gate_evaluator: PfpGateEvaluatorPort) -> None:
        self.gate_evaluator = gate_evaluator

    def evaluate(
        self,
        candidate_id: Union[str, PilotId, RequestId],
        candidate_state: Dict[str, Any],
    ) -> Result[GateReceipt, DomainError]:
        """Evaluate candidate state against tribunal gates."""
        try:
            cid = str(candidate_id.value if isinstance(candidate_id, (PilotId, RequestId)) else candidate_id)
            receipt = self.gate_evaluator.evaluate_tribunal(cid, candidate_state)
            return Result.ok(receipt)
        except Exception as exc:
            return Result.err(
                DomainError(
                    code=RefusalCode.GATE_REJECTED,
                    message=f"Tribunal evaluation failed: {str(exc)}",
                )
            )
