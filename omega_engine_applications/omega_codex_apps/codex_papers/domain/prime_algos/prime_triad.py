"""Algorithm Prime Triad (Prime -1, 000, 001, 002) Domain Models."""

from __future__ import annotations

from dataclasses import dataclass
from enum import Enum
from typing import Optional


class PrimeStage(str, Enum):
    """The stages of the Prime Triad."""

    PRIME_MINUS_1 = "PRIME_-1"  # Candidate Proposal Engine
    PRIME_000 = "PRIME_000"      # 7-Step Local Runtime Declaration Order
    PRIME_001 = "PRIME_001"      # Boundary & Transport Adapter Checks
    PRIME_002 = "PRIME_002"      # Master Continuation Predicate CanContinue_n


@dataclass(frozen=True)
class PrimeDeclarationOrder:
    """The 7-step local runtime declaration order for Prime 000.

    Step 0: Source Locus / Grounding Hash
    Step 1: Candidate Carrier C^0
    Step 2: Observer Probe J_L
    Step 3: Admitted Primitive Difference omega in C^1
    Step 4: ZeroRel Delta(s) = 0
    Step 5: Witness / Refusal chi
    Step 6: Quotient / Lift Policy
    """

    source_locus_hash: str
    candidate_carrier: str
    observer_probe: str
    primitive_difference: str
    zero_rel: str
    witness_or_refusal: str
    quotient_lift_policy: str

    def is_complete(self) -> bool:
        return all([
            bool(self.source_locus_hash.strip()),
            bool(self.candidate_carrier.strip()),
            bool(self.observer_probe.strip()),
            bool(self.primitive_difference.strip()),
            bool(self.zero_rel.strip()),
            bool(self.witness_or_refusal.strip()),
            bool(self.quotient_lift_policy.strip()),
        ])


@dataclass(frozen=True)
class CandidatePacket:
    """Untrusted raw input packet at Prime -1."""

    packet_id: str
    raw_payload: str
    locus_id: str
    enters_dda_trace: bool = False
    refusal_reason: Optional[str] = None


@dataclass(frozen=True)
class AdmittedPacket:
    """Packet admitted at Prime 000 with complete declaration order."""

    packet_id: str
    declaration: PrimeDeclarationOrder
    carrier_degree: int
    scoped_status: str = "LOCAL_GREEN_FOR_SCOPE"
    authority_effect: str = "None"

    def __post_init__(self) -> None:
        if self.authority_effect != "None":
            raise ValueError("AuthorityEffect must be 'None'")
        if not self.declaration.is_complete():
            raise ValueError("AdmittedPacket must have a complete 7-step declaration order.")


@dataclass(frozen=True)
class MasterContinuationPredicate:
    """Prime 002: Master continuation predicate CanContinue_n.

    Evaluates the 9 canonical conjuncts:
    1. OutstandingObligation
    2. HigherObligationWitness
    3. NextCarrierDeclared
    4. AdapterSound
    5. DetectorAdequate
    6. MinimalLicensedLift
    7. SkeletonPreserved
    8. BudgetAvailable
    9. not GTLARefusal
    """

    outstanding_obligation: bool
    higher_obligation_witness: bool
    next_carrier_declared: bool
    adapter_sound: bool
    detector_adequate: bool
    minimal_licensed_lift: bool
    skeleton_preserved: bool
    budget_available: bool
    gtla_refusal: bool

    def can_continue(self) -> bool:
        return (
            self.outstanding_obligation
            and self.higher_obligation_witness
            and self.next_carrier_declared
            and self.adapter_sound
            and self.detector_adequate
            and self.minimal_licensed_lift
            and self.skeleton_preserved
            and self.budget_available
            and (not self.gtla_refusal)
        )
