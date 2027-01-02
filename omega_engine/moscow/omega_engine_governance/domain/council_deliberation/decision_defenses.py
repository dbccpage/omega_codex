"""Defenses in the OEGOV003 decision path: inputs, records and the port that evaluates them.

AuthorityEffect: None. This module holds values; it grants no authority and never mutates a
decision, a session or a roster.

The vote rule decides what the ballots say. The evidence the supporting seats used is a
separate finite table, kept apart from the ballots (plan section 3.3, L3: a rule that sees
only ballots can know less than the pooled evidence). Four defenses read that table:

* D-a redundancy floor (L1): the least number of supporting members that separate a
  question-distinct carrier pair must reach ``k + 1``, else ``REDUNDANCY_BELOW_FLOOR``.
* D-b evidence citation: every supporting seat cites a declared item (``UNCITED_SUPPORT``,
  ``UNKNOWN_EVIDENCE_ITEM``).
* D-c staleness: a re-check is triggered by F1, F3, F7 or a target change, never by F2 alone
  (trigger rule as corrected 2026-11-06; a trigger is not a claim that the decision is lost).
* D-e pivotality: the record lists the pivotal seats.

**Where the rule lives.** The defenses and the vote rule are evaluated in Rust
(``omega_contracts::enforcement::governance::blackrod`` and
``omega_contracts::council_standard_decision``) behind the runtime actions
``council_decision_defend`` and ``council_standard_decision``. Python reaches them through the
:class:`IDecisionDefender` port; the adapter is
``infrastructure/council_deliberation/rust_decision_defender.py``. The Python bodies were
retired on 2026-11-08 after ``tests/omega_contracts/council_standard_decision_parity.rs`` held
the Rust rule equal to their frozen capture (over 400 defense vectors, 360 decision vectors
and a 10,790-row exhaustive sweep); they can be read at git ``7616a1e03``.

All values are integers or exact digests. No float appears.
"""

from __future__ import annotations

from dataclasses import dataclass
from typing import Final, Protocol

from omega_engine_governance.domain.council_deliberation.decision import (
    CouncilDecision,
    canonical_bytes,
    content_digest,
    require_identifier,
)
from omega_engine_governance.domain.shared_kernel.value_objects.digest import Digest
from omega_engine_governance.domain.shared_kernel.value_objects.domain_invariant_error import (
    DomainInvariantError,
)

SUPPORTED: Final = "SUPPORTED_PROPOSAL"
NOT_SUPPORTED: Final = "NOT_SUPPORTED"

CURRENT: Final = "CURRENT"
CONFIRMED_AFTER_RECHECK: Final = "CONFIRMED_AFTER_RECHECK"
REOPENED: Final = "REOPENED"

MAX_CARRIER_POINTS: Final = 4096
MAX_MEMBERS: Final = 256
MAX_ITEMS: Final = 1024


def _require_int(value: object, code: str) -> int:
    if type(value) is not int or value < 0:
        raise DomainInvariantError(code)
    return value


def _table(values: object, code: str) -> tuple[int, ...]:
    if type(values) is not tuple:
        raise DomainInvariantError(code)
    return tuple(_require_int(value, code) for value in values)


@dataclass(frozen=True, slots=True)
class EvidenceItem:
    """A declared evidence item: an id and the digest of the observation it names."""

    item_id: str
    digest: str

    def __post_init__(self) -> None:
        require_identifier(self.item_id)
        if type(self.digest) is not str:
            raise DomainInvariantError("SHA256_REQUIRED")
        Digest.sha256(self.digest)


@dataclass(frozen=True, slots=True)
class MemberTable:
    """The observation table of one seat over the carrier, and the items it cites."""

    seat_id: str
    values: tuple[int, ...]
    cites: tuple[str, ...] = ()

    def __post_init__(self) -> None:
        require_identifier(self.seat_id)
        object.__setattr__(self, "values", _table(self.values, "INVALID_EVIDENCE_TABLE"))
        if type(self.cites) is not tuple:
            raise DomainInvariantError("INVALID_EVIDENCE_CITATION")
        for cite in self.cites:
            require_identifier(cite)
        object.__setattr__(self, "cites", tuple(sorted(set(self.cites))))

    def to_payload(self) -> dict:
        return {"seat_id": self.seat_id, "values": list(self.values), "cites": list(self.cites)}


@dataclass(frozen=True, slots=True)
class EvidenceBasis:
    """Finite carrier, the question ``q`` on it, member tables, declared items, optional ``t``."""

    carrier: tuple[int, ...]
    question: tuple[int, ...]
    members: tuple[MemberTable, ...]
    items: tuple[EvidenceItem, ...] = ()
    target: tuple[int, ...] | None = None

    def __post_init__(self) -> None:
        carrier = _table(self.carrier, "INVALID_EVIDENCE_CARRIER")
        if len(carrier) > MAX_CARRIER_POINTS or any(
            later <= earlier for earlier, later in zip(carrier, carrier[1:])
        ):
            raise DomainInvariantError("INVALID_EVIDENCE_CARRIER")
        object.__setattr__(self, "carrier", carrier)
        width = len(carrier)
        question = _table(self.question, "INVALID_EVIDENCE_TABLE")
        if len(question) != width:
            raise DomainInvariantError("EVIDENCE_TABLE_MISALIGNED", "question")
        object.__setattr__(self, "question", question)
        if type(self.members) is not tuple or len(self.members) > MAX_MEMBERS:
            raise DomainInvariantError("INVALID_EVIDENCE_MEMBERS")
        if any(type(member) is not MemberTable for member in self.members):
            raise DomainInvariantError("INVALID_EVIDENCE_MEMBERS")
        for member in self.members:
            if len(member.values) != width:
                raise DomainInvariantError("EVIDENCE_TABLE_MISALIGNED", member.seat_id)
        if len({member.seat_id for member in self.members}) != len(self.members):
            raise DomainInvariantError("DUPLICATE_EVIDENCE_MEMBER")
        object.__setattr__(
            self, "members", tuple(sorted(self.members, key=lambda member: member.seat_id))
        )
        if type(self.items) is not tuple or len(self.items) > MAX_ITEMS:
            raise DomainInvariantError("INVALID_EVIDENCE_ITEMS")
        if any(type(item) is not EvidenceItem for item in self.items):
            raise DomainInvariantError("INVALID_EVIDENCE_ITEMS")
        if len({item.item_id for item in self.items}) != len(self.items):
            raise DomainInvariantError("DUPLICATE_EVIDENCE_ITEM")
        object.__setattr__(self, "items", tuple(sorted(self.items, key=lambda item: item.item_id)))
        if self.target is not None:
            target = _table(self.target, "INVALID_EVIDENCE_TABLE")
            if len(target) != width:
                raise DomainInvariantError("EVIDENCE_TABLE_MISALIGNED", "target")
            object.__setattr__(self, "target", target)

    def member(self, seat_id: str) -> MemberTable | None:
        return next((member for member in self.members if member.seat_id == seat_id), None)

    def to_payload(self) -> dict:
        return {
            "carrier": list(self.carrier),
            "question": list(self.question),
            "members": [member.to_payload() for member in self.members],
            "items": [{"item_id": item.item_id, "digest": item.digest} for item in self.items],
            "target": None if self.target is None else list(self.target),
        }


@dataclass(frozen=True, slots=True)
class DefensePolicy:
    """The declared floor ``k`` for one question class; redundancy ``k + 1`` is required."""

    question_class: str
    k: int

    def __post_init__(self) -> None:
        require_identifier(self.question_class)
        _require_int(self.k, "INVALID_REDUNDANCY_FLOOR")

    @property
    def required_redundancy(self) -> int:
        return self.k + 1


@dataclass(frozen=True, slots=True)
class DefenseReason:
    """A typed reason a decision is not supported, or was re-opened."""

    code: str
    detail: str = ""

    def to_payload(self) -> dict:
        return {"code": self.code, "detail": self.detail}


@dataclass(frozen=True, slots=True)
class DefendedRecord:
    """The decision record after the defenses: outcome, status, citations, pivotal seats."""

    vote_outcome: str
    status: str
    reasons: tuple[DefenseReason, ...]
    citations: tuple[tuple[str, tuple[str, ...]], ...]
    pivotal_seats: tuple[str, ...]
    min_redundancy: int | None
    required_redundancy: int
    target_checked: bool
    basis_digest: Digest

    def to_payload(self) -> dict:
        return {
            "vote_outcome": self.vote_outcome,
            "status": self.status,
            "reasons": [reason.to_payload() for reason in self.reasons],
            "citations": [[seat_id, list(items)] for seat_id, items in self.citations],
            "pivotal_seats": list(self.pivotal_seats),
            "min_redundancy": self.min_redundancy,
            "required_redundancy": self.required_redundancy,
            "target_checked": self.target_checked,
            "basis_digest": self.basis_digest.value,
            "authority_effect": "None",
        }


def basis_digest(decision: CouncilDecision, basis: EvidenceBasis, policy: DefensePolicy) -> Digest:
    return content_digest(
        canonical_bytes(
            {
                "context_digest": decision.context.digest.value,
                "ballots": [
                    [ballot.seat_id, ballot.choice.value]
                    for ballot in sorted(decision.ballots, key=lambda b: b.seat_id)
                ],
                "basis": basis.to_payload(),
                "question_class": policy.question_class,
                "k": policy.k,
            }
        )
    )


@dataclass(frozen=True, slots=True)
class StalenessVerdict:
    """Result of :func:`reassess`: the forces seen, whether a re-check ran, and its outcome."""

    status: str
    forces: tuple[str, ...]
    triggers: tuple[str, ...]
    rechecked: bool
    reasons: tuple[DefenseReason, ...]
    record: DefendedRecord | None

    def to_payload(self) -> dict:
        return {
            "status": self.status,
            "forces": list(self.forces),
            "triggers": list(self.triggers),
            "rechecked": self.rechecked,
            "reasons": [reason.to_payload() for reason in self.reasons],
            "record": None if self.record is None else self.record.to_payload(),
            "authority_effect": "None",
        }


class IDecisionDefender(Protocol):
    """Port: evaluate the decision defenses. Refusals raise ``DomainInvariantError`` by name."""

    def defend(
        self, decision: CouncilDecision, basis: EvidenceBasis, policy: DefensePolicy
    ) -> DefendedRecord:
        """Apply D-a, D-b, D-e and the target check to a decision."""
        ...

    def reassess(
        self, decision: CouncilDecision, policy: DefensePolicy, prior: EvidenceBasis,
        current: EvidenceBasis, record: DefendedRecord,
        current_decision: CouncilDecision | None = None,
    ) -> StalenessVerdict:
        """Decide whether a stored decision stands on ``current`` (D-c)."""
        ...
