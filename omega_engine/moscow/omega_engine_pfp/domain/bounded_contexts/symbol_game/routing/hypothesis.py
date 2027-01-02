"""Routing hypothesis value object.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any


@dataclass(frozen=True, slots=True)
class RoutingHypothesis:
    """Hypothesis representing predicted routing weights and efficiency."""

    hypothesis_id: str
    target_regime: str
    routing_weights: dict[str, float]
    predicted_efficiency: float

    @classmethod
    def create(
        cls,
        *,
        hypothesis_id: str,
        target_regime: str,
        routing_weights: dict[str, float],
        predicted_efficiency: float,
    ) -> RoutingHypothesis:
        return cls(
            hypothesis_id=hypothesis_id,
            target_regime=target_regime,
            routing_weights=dict(routing_weights),
            predicted_efficiency=predicted_efficiency,
        )

    def to_dict(self) -> dict[str, Any]:
        return {
            "hypothesis_id": self.hypothesis_id,
            "target_regime": self.target_regime,
            "routing_weights": self.routing_weights,
            "predicted_efficiency": self.predicted_efficiency,
        }


LearningPolicyV1 = RoutingHypothesis
