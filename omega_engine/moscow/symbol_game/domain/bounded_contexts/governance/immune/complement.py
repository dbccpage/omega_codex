"""Bounded Complement Cascade Recruitment (U16).

Effector recruitment cascade capped by an explicit integer budget, decided in
Rust (``omega_epistemic_immune_system::pfp_turn_loop``).
AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass
from enum import Enum

from .ports import decide


class ComplementStage(str, Enum):
    C1_INITIATION = "C1_INITIATION"
    C3_AMPLIFICATION = "C3_AMPLIFICATION"
    MAC_TERMINAL = "MAC_TERMINAL"


@dataclass(frozen=True, slots=True)
class ComplementCascadeReceipt:
    initial_triggers: int
    recruited_effectors: int
    max_recruitment_budget: int
    reached_terminal_mac: bool
    budget_exhausted: bool
    stage: ComplementStage
    authority_effect: str = "None"


@dataclass(frozen=True, slots=True)
class ComplementCascade:
    max_recruitment_budget: int = 10
    amplification_factor: int = 4

    def __post_init__(self) -> None:
        if not isinstance(self.max_recruitment_budget, int) or self.max_recruitment_budget < 1:
            raise ValueError("max_recruitment_budget must be integer >= 1")
        if not isinstance(self.amplification_factor, int) or self.amplification_factor < 1:
            raise ValueError("amplification_factor must be integer >= 1")

    def execute(self, initial_triggers: int) -> ComplementCascadeReceipt:
        answer = decide({
            "operation": "complement",
            "max_recruitment_budget": self.max_recruitment_budget,
            "amplification_factor": self.amplification_factor,
            "initial_triggers": initial_triggers,
        })
        return ComplementCascadeReceipt(
            initial_triggers=answer["initial_triggers"],
            recruited_effectors=answer["recruited_effectors"],
            max_recruitment_budget=answer["max_recruitment_budget"],
            reached_terminal_mac=answer["reached_terminal_mac"],
            budget_exhausted=answer["budget_exhausted"],
            stage=ComplementStage(answer["stage"]),
        )
