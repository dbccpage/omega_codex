"""Frozen standard-proposal inputs and exact vote arithmetic. AuthorityEffect: None."""

from __future__ import annotations

import hashlib
import json
from dataclasses import dataclass, replace
from enum import Enum
from fractions import Fraction
from types import MappingProxyType

from omega_engine_governance.domain.council_deliberation.council_jurisdiction import (
    CouncilJurisdiction,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)
from omega_engine_governance.domain.shared_kernel.value_objects.identifier import Identifier
from omega_engine_governance.domain.swarm_control.council_vote_choice import CouncilVoteChoice

STANDARD_POLICY = "standard-proposal-v1"
POLICY_RULES = MappingProxyType(
    {
        "id": STANDARD_POLICY,
        "quorum": "2 * participating_weight > seated_voting_weight",
        "approval": "2 * aye_weight > participating_weight",
        "abstentions": "participate without affirmative weight",
        "recusals": "cannot vote; retain seated voting weight",
        "authority_effect": "None",
    }
)


def outcome_from_weights(electorate: Fraction, participating: Fraction, aye: Fraction) -> str:
    """The ``standard-proposal-v1`` outcome from the three exact weights."""
    if 2 * participating <= electorate:
        return "NO_QUORUM"
    if 2 * aye <= participating:
        return "REJECTED"
    return "SUPPORTED_PROPOSAL"


def canonical_bytes(payload: dict) -> bytes:
    return json.dumps(payload, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode()


def content_digest(content: bytes) -> Digest:
    return Digest.sha256(hashlib.sha256(content).hexdigest())


def require_identifier(value: str) -> None:
    if type(value) is not str or value != value.strip():
        raise DomainInvariantError("INVALID_DECISION_IDENTIFIER")
    Identifier(value)


class SeatRole(str, Enum):
    VOTER = "VOTER"
    OBSERVER = "OBSERVER"
    BLACKROD = "BLACKROD"


@dataclass(frozen=True, slots=True)
class CouncilSeat:
    seat_id: str
    weight: Fraction
    role: SeatRole = SeatRole.VOTER
    recused: bool = False

    def __post_init__(self) -> None:
        require_identifier(self.seat_id)
        if type(self.role) is not SeatRole or type(self.recused) is not bool:
            raise DomainInvariantError("INVALID_SEAT_ROLE")
        if type(self.weight) is not Fraction:
            raise DomainInvariantError("EXACT_WEIGHT_REQUIRED")
        valid_weight = self.weight > 0 if self.role is SeatRole.VOTER else self.weight == 0
        if not valid_weight:
            raise DomainInvariantError("INVALID_SEAT_WEIGHT")

    def to_payload(self) -> dict:
        return {
            "seat_id": self.seat_id,
            "weight": [self.weight.numerator, self.weight.denominator],
            "role": self.role.value,
            "recused": self.recused,
        }


def configured_seats(
    council_id: str, roster_revision: str, seats: tuple[CouncilSeat, ...],
    contract_digest: Digest, policy_id: str,
) -> tuple[CouncilSeat, ...]:
    """Validate the shared, host-owned part of a profile and frozen context."""
    for value in (council_id, roster_revision):
        require_identifier(value)
    if type(policy_id) is not str or policy_id != STANDARD_POLICY:
        raise DomainInvariantError("UNSUPPORTED_DECISION_POLICY")
    if type(contract_digest) is not Digest or contract_digest != Digest.sha256(contract_digest):
        raise DomainInvariantError("SHA256_REQUIRED")
    if type(seats) is not tuple or not seats:
        raise DomainInvariantError("FROZEN_ELECTORATE_REQUIRED")
    if any(type(seat) is not CouncilSeat for seat in seats):
        raise DomainInvariantError("INVALID_SEAT")
    if len({seat.seat_id for seat in seats}) != len(seats):
        raise DomainInvariantError("DUPLICATE_SEAT")
    if sum((seat.weight for seat in seats), Fraction()) <= 0:
        raise DomainInvariantError("EMPTY_ELECTORATE")
    return tuple(sorted(seats, key=lambda seat: seat.seat_id))


@dataclass(frozen=True, slots=True)
class DecisionContext:
    council_id: str
    roster_revision: str
    seats: tuple[CouncilSeat, ...]
    motion_id: str
    motion_revision: int
    motion_digest: Digest
    evidence_digest: Digest
    contract_digest: Digest
    policy_id: str
    jurisdiction: CouncilJurisdiction | None = None
    appeal_binding: Digest | None = None

    def __post_init__(self) -> None:
        object.__setattr__(self, "seats", configured_seats(
            self.council_id, self.roster_revision, self.seats, self.contract_digest, self.policy_id,
        ))
        require_identifier(self.motion_id)
        if type(self.motion_revision) is not int or self.motion_revision < 1:
            raise DomainInvariantError("INVALID_MOTION_REVISION")
        for digest in (self.motion_digest, self.evidence_digest):
            if type(digest) is not Digest or digest != Digest.sha256(digest):
                raise DomainInvariantError("SHA256_REQUIRED")
        if self.jurisdiction is not None:
            if type(self.jurisdiction) is not CouncilJurisdiction:
                raise DomainInvariantError("INVALID_COUNCIL_JURISDICTION")
            self.jurisdiction.__post_init__()
            self.jurisdiction.validate_council(self.council_id)
        if self.appeal_binding is not None:
            if (type(self.appeal_binding) is not Digest or self.appeal_binding != Digest.sha256(self.appeal_binding)
                    or self.jurisdiction is None):
                raise DomainInvariantError("INVALID_APPEAL_BINDING")

    @property
    def decision_schema(self) -> str:
        if self.appeal_binding is not None:
            return "oegov-standard-decision-v3"
        return "oegov-standard-decision-v2" if self.jurisdiction is not None else "oegov-standard-decision-v1"

    def require_decision_scope(self) -> None:
        if self.jurisdiction is not None:
            self.jurisdiction.require_decision_scope(self.council_id)

    @property
    def electorate_weight(self) -> Fraction:
        return sum((seat.weight for seat in self.seats), Fraction())

    def to_payload(self) -> dict:
        return {
            "council_id": self.council_id,
            "roster_revision": self.roster_revision,
            "seats": [seat.to_payload() for seat in sorted(self.seats, key=lambda s: s.seat_id)],
            "motion_id": self.motion_id,
            "motion_revision": self.motion_revision,
            "motion_digest": self.motion_digest.value,
            "evidence_digest": self.evidence_digest.value,
            "contract_digest": self.contract_digest.value,
            "policy_id": self.policy_id,
            **({"jurisdiction": self.jurisdiction.to_payload()} if self.jurisdiction is not None else {}),
            **({"appeal_binding": self.appeal_binding.value} if self.appeal_binding is not None else {}),
        }

    @property
    def digest(self) -> Digest:
        return content_digest(
            canonical_bytes({"context": self.to_payload(), "policy": dict(POLICY_RULES)})
        )


@dataclass(frozen=True, slots=True)
class SignedBallot:
    session_id: str
    context_digest: Digest
    principal_id: str
    seat_id: str
    grant_id: str
    choice: CouncilVoteChoice
    signature: str

    def __post_init__(self) -> None:
        for value in (self.session_id, self.principal_id, self.seat_id, self.grant_id):
            require_identifier(value)
        if type(self.context_digest) is not Digest:
            raise DomainInvariantError("INVALID_CONTEXT_DIGEST")
        Digest.sha256(self.context_digest)
        if type(self.choice) is not CouncilVoteChoice:
            raise DomainInvariantError("INVALID_VOTE_CHOICE")
        if type(self.signature) is not str or len(self.signature) != 64:
            raise DomainInvariantError("INVALID_BALLOT_SIGNATURE")
        if any(char not in "0123456789abcdef" for char in self.signature):
            raise DomainInvariantError("INVALID_BALLOT_SIGNATURE")

    def signing_payload(self) -> dict:
        return {
            "scheme": "oegov-ballot-hmac-sha256-v1",
            "session_id": self.session_id,
            "context_digest": self.context_digest.value,
            "principal_id": self.principal_id,
            "seat_id": self.seat_id,
            "grant_id": self.grant_id,
            "choice": self.choice.value,
        }

    def to_payload(self) -> dict:
        return {**self.signing_payload(), "signature": self.signature}


@dataclass(frozen=True, slots=True)
class CouncilDecision:
    context: DecisionContext
    ballots: tuple[SignedBallot, ...] = ()

    def __post_init__(self) -> None:
        if type(self.context) is not DecisionContext or type(self.ballots) is not tuple:
            raise DomainInvariantError("INVALID_DECISION_STATE")
        seats = {seat.seat_id: seat for seat in self.context.seats}
        seen: set[str] = set()
        for ballot in self.ballots:
            if type(ballot) is not SignedBallot or ballot.context_digest != self.context.digest:
                raise DomainInvariantError("BALLOT_CONTEXT_MISMATCH")
            seat = seats.get(ballot.seat_id)
            if seat is None or seat.role is not SeatRole.VOTER or seat.recused:
                raise DomainInvariantError("INELIGIBLE_VOTER")
            if ballot.seat_id in seen:
                raise DomainInvariantError("DUPLICATE_VOTE")
            seen.add(ballot.seat_id)

    def with_ballots(self, ballots: tuple[SignedBallot, ...]) -> CouncilDecision:
        return replace(self, ballots=self.ballots + ballots)

    @property
    def participating_weight(self) -> Fraction:
        voters = {ballot.seat_id for ballot in self.ballots}
        return sum(
            (seat.weight for seat in self.context.seats if seat.seat_id in voters), Fraction()
        )

    @property
    def aye_weight(self) -> Fraction:
        voters = {
            ballot.seat_id for ballot in self.ballots if ballot.choice is CouncilVoteChoice.AYE
        }
        return sum(
            (seat.weight for seat in self.context.seats if seat.seat_id in voters), Fraction()
        )

    @property
    def outcome(self) -> str:
        return outcome_from_weights(
            self.context.electorate_weight, self.participating_weight, self.aye_weight
        )

    def receipt_digest(self, session_id: str) -> Digest:
        return content_digest(
            canonical_bytes(
                {
                    "schema": self.context.decision_schema,
                    "session_id": session_id,
                    "context_digest": self.context.digest.value,
                    "ballots": [
                        ballot.to_payload()
                        for ballot in sorted(self.ballots, key=lambda b: b.seat_id)
                    ],
                    "outcome": self.outcome,
                    "authority_effect": "None",
                }
            )
        )

    def validate_decree(
        self, session_id: str, council_id: str, text: str, receipt_digest: Digest | None
    ) -> None:
        self.context.require_decision_scope()
        if (
            self.outcome != "SUPPORTED_PROPOSAL"
            or council_id != self.context.council_id
            or type(text) is not str
            or content_digest(text.encode()) != self.context.motion_digest
            or receipt_digest != self.receipt_digest(session_id)
        ):
            raise DomainInvariantError("INVALID_DECISION_DECREE")
