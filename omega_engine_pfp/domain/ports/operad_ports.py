"""Domain ports (protocols) for operadic routing, Terms receipts, and graft evaluation.

AuthorityEffect: None.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Any, Mapping, Protocol, runtime_checkable

from omega_engine.moscow.operads.domain.pfp_operad.graft import PlanarGraft


@dataclass(frozen=True, slots=True)
class OperadPortReceipt:
    """AuthorityEffect: None receipt emitted across operadic port boundaries."""

    receipt_id: str
    holds_on: tuple[str, ...]
    supplies_terms: tuple[str, ...] = ()
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if type(self.receipt_id) is not str or not self.receipt_id.strip():
            raise ValueError("receipt_id must be a non-empty str")
        if type(self.holds_on) is not tuple:
            raise TypeError("holds_on must be a tuple of non-empty Terms strings")
        if not self.holds_on or any(type(term) is not str or not term.strip() for term in self.holds_on):
            raise ValueError("holds_on Terms must be non-empty")
        if type(self.supplies_terms) is not tuple:
            raise TypeError("supplies_terms must be a tuple of non-empty strings")
        if any(type(link) is not str or not link.strip() for link in self.supplies_terms):
            raise ValueError("supplies_terms entries must be non-empty")
        if self.authority_effect != "None":
            raise ValueError("authority_effect must be 'None'")


@runtime_checkable
class IOperadRouter(Protocol):
    """Port interface for dispatching operad morphisms and verifying slices."""

    def route_morphism(self, name: str, args: Any) -> Any:
        """Route and execute an operad morphism."""
        ...

    def check_slice(self, agent_role: str, morphism_name: str) -> None:
        """Verify that agent role has capability slice license for morphism."""
        ...


@runtime_checkable
class IPlanarGraftEvaluator(Protocol):
    """Port interface for evaluating planar graft site invariants on declared Terms."""

    def evaluate_graft(
        self, graft: PlanarGraft, context: Mapping[str, Any]
    ) -> tuple[bool, str]:
        """Evaluate planar graft invariants at V, E, or T site."""
        ...


__all__ = [
    "IOperadRouter",
    "IPlanarGraftEvaluator",
    "OperadPortReceipt",
]
