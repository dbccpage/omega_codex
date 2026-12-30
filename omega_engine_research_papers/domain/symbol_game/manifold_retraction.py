"""Discrete Manifold Retraction and Strict Descent Logic.

Proposer-host interaction proceeds strictly through discrete manifold retraction turns
verifying Strict Descent on (Gamma_2, Phi_1, defect_count) under DDC alphabet.
"""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction


@dataclass(frozen=True)
class StrictDescentState:
    """The 3-tuple state (Gamma_2, Phi_1, defect_count) tracking obstruction mass."""

    gamma2: Fraction
    phi1: Fraction
    defect_count: int

    def __post_init__(self) -> None:
        if self.gamma2 < Fraction(0, 1) or self.phi1 < Fraction(0, 1):
            raise ValueError("Curvature and quotient defect mass cannot be negative.")
        if self.defect_count < 0:
            raise ValueError("defect_count must be non-negative.")

    def is_terminal_zero(self) -> bool:
        return (
            self.gamma2 == Fraction(0, 1)
            and self.phi1 == Fraction(0, 1)
            and self.defect_count == 0
        )

    def is_strictly_less_than(self, other: StrictDescentState) -> bool:
        """Lexicographical strict descent check on (gamma2, phi1, defect_count)."""
        if self.gamma2 < other.gamma2:
            return True
        if self.gamma2 == other.gamma2:
            if self.phi1 < other.phi1:
                return True
            if self.phi1 == other.phi1:
                return self.defect_count < other.defect_count
        return False


@dataclass(frozen=True)
class RetractionTurn:
    """A discrete manifold retraction turn between proposer and host."""

    turn_id: int
    pre_state: StrictDescentState
    post_state: StrictDescentState
    move_rune: str
    receipt_digest: str
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")


class ManifoldRetractionGuard:
    """Enforces strict descent across retraction turns."""

    @staticmethod
    def verify_turn(turn: RetractionTurn) -> bool:
        """Returns True if the turn strictly descends or cleanly terminalizes."""
        if turn.move_rune == "T" and turn.post_state == turn.pre_state:
            return True
        return turn.post_state.is_strictly_less_than(turn.pre_state)
