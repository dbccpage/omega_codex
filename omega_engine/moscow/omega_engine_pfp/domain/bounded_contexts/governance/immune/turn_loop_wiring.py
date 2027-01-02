"""Turn-Loop Immune Coordinator wiring OEEIS into the U05 Turn Driver (U16).

Coordinates the Seven Turn-Loop Check Points:
1. MHC: Windowed Epitope Presentation for candidate diffs/prompts.
2. (Thymus: retired with the legacy thymus copy; it never took part in a turn.)
3. Treg: Regulatory T-cell suppression active on zero global defect Phi_1 = 0 to prevent false-alarm paralysis.
4. Allostery: Cooperative quorum consensus with exact integer Hill coefficient (H(2)=1/2, H(3)=81/97).
5. Proofreading: Hopfield-Ninio kinetic delay requiring multi-step persistence before irreversible action.
6. Danger Gate: Polly Matzinger two-signal gating; quarantine requires BOTH Signal 1 and Signal 2.
7. Complement: Bounded effector recruitment cascade strictly capped by integer budget.

The pipeline is decided in Rust (``omega_epistemic_immune_system::pfp_turn_loop``,
action ``pfp_immune_turn_loop``); this coordinator holds the parameters and the
proofreading count.

AuthorityEffect: None.
"""
from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from typing import Sequence

from .allostery import AllostericQuorumGate, QuorumState
from .complement import ComplementCascade
from .danger_gate import (
    DangerDecision,
    Signal1AstMatch,
    Signal2DangerState,
    TwoSignalDangerGate,
    signal2_request,
)
from .mhc import MhcPresentationWindow
from .ports import decide
from .proofreading import KineticProofreader


@dataclass(frozen=True, slots=True)
class ImmuneTurnVerdict:
    """Outcome of 7-point immune evaluation on a turn candidate."""

    quarantined: bool
    disposition: str
    decision: DangerDecision
    slices_presented: int
    treg_suppression_active: bool
    quorum_state: QuorumState
    proofreading_confirmed: bool
    complement_effectors: int
    complement_budget_exhausted: bool
    rationale: str
    authority_effect: str = "None"


class TurnLoopImmuneCoordinator:
    """Orchestrates 7-point OEEIS immune monitoring on turn candidates."""

    def __init__(
        self,
        mhc_window: MhcPresentationWindow | None = None,
        allostery: AllostericQuorumGate | None = None,
        proofreader: KineticProofreader | None = None,
        danger_gate: TwoSignalDangerGate | None = None,
        complement: ComplementCascade | None = None,
    ) -> None:
        self.mhc = mhc_window or MhcPresentationWindow(window_size=64, stride=32)
        self.allostery = allostery or AllostericQuorumGate(hill_coefficient=4, kd=2)
        self.proofreader = proofreader or KineticProofreader(required_delay_steps=2)
        self.danger_gate = danger_gate or TwoSignalDangerGate()
        self.complement = complement or ComplementCascade(max_recruitment_budget=10, amplification_factor=4)

    def evaluate_candidate_move(
        self,
        current_phi1: int,
        proposed_diff: str,
        signal1_matches: Sequence[Signal1AstMatch],
        signal2_danger: Signal2DangerState | None,
        detector_votes: int = 1,
    ) -> ImmuneTurnVerdict:
        """Run the turn pipeline natively; only the proofreading count is kept here."""
        epitopes = [match.epitope_name for match in signal1_matches]
        finding_key = f"epitope_{epitopes[0]}" if epitopes else None
        observed = self.proofreader.observations.get(finding_key, 0) if finding_key else 0
        answer = decide({
            "operation": "turn",
            "current_phi1": current_phi1,
            "proposed_diff": proposed_diff,
            "signal1_epitopes": epitopes,
            "signal2": signal2_request(signal2_danger),
            "detector_votes": detector_votes,
            "mhc": {"window_size": self.mhc.window_size, "stride": self.mhc.stride},
            "allostery": {
                "hill_coefficient": self.allostery.hill_coefficient,
                "kd": self.allostery.kd,
                "quiescent_ceiling": str(Fraction(self.allostery.quiescent_ceiling)),
                "active_floor": str(Fraction(self.allostery.active_floor)),
            },
            "proofreading": {
                "required_delay_steps": self.proofreader.required_delay_steps,
                "observed": observed,
            },
            "complement": {
                "max_recruitment_budget": self.complement.max_recruitment_budget,
                "amplification_factor": self.complement.amplification_factor,
            },
        })
        update = answer["proofreading_update"]
        if update is not None:
            self.proofreader.observations[update["finding_key"]] = update["observed"]
        return ImmuneTurnVerdict(
            quarantined=answer["quarantined"],
            disposition=answer["disposition"],
            decision=DangerDecision(answer["decision"]),
            slices_presented=answer["slices_presented"],
            treg_suppression_active=answer["treg_suppression_active"],
            quorum_state=QuorumState(answer["quorum_state"]),
            proofreading_confirmed=answer["proofreading_confirmed"],
            complement_effectors=answer["complement_effectors"],
            complement_budget_exhausted=answer["complement_budget_exhausted"],
            rationale=answer["rationale"],
            authority_effect="None",
        )
