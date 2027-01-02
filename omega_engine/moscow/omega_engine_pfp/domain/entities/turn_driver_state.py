"""Domain state entities and packets for turn driving. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import asdict, dataclass, field
from typing import Any


@dataclass
class EngineTurnStateV1:
    round_seq: int
    specification_digest: str
    current_phi1: int
    current_gamma2: int
    open_defect_count: int
    previous_code: str | None = None
    previous_diff: str | None = None
    open_obligations: list[str] = field(default_factory=list)
    promoted_operands: list[str] = field(default_factory=list)
    cemetery_count: int = 0

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class PromptPolicyV1:
    regime_id: str
    regime_kind: str
    admitted_constructors: list[str] = field(default_factory=list)
    kill_conditions: list[str] = field(default_factory=list)
    required_reply_fields: list[str] = field(default_factory=list)
    max_tokens: int = 4096

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)


@dataclass
class DriverMovePacket:
    candidate_id: str
    proposed_diff: str
    declared_phi1: int
    declared_gamma2: int
    summary: str

    def to_dict(self) -> dict[str, Any]:
        return asdict(self)
