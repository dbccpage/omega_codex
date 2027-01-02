"""True-I3 **board residual** - honesty freeze after MA-S5 process path.

MA-S5 can bind I3-class process packets to jobs. The **board** remains OPEN
until a human operator funds multi-host / human-Green fireproof evidence and
explicitly closes it. Agents cannot close the board.

AuthorityEffect: None. PASS_PROCESS != board closed != GlobalGreen.
"""

from __future__ import annotations

from dataclasses import dataclass
from datetime import datetime, timezone
from typing import Any, Dict, Optional, Sequence

RESIDUAL_ID = "True-I3"
RESIDUAL_CODE = "OEARS-TRUE-I3-BOARD-OPEN"
BOARD_STATUS = "OPEN"

# Operator checklist items required before a human may close (not enforced here
# as auto-close - only documented for residual honesty).
FUNDED_CLOSE_CHECKLIST: tuple[str, ...] = (
    "producer_host_identity_recorded",
    "green_host_or_human_distinct_from_producer",
    "subject_ref_and_git_sha_frozen",
    "evidence_refs_nonempty",
    "operator_id_non_agent",
    "explicit_human_close_authorization",
    "no_GlobalGreen_claim",
)


class TrueI3BoardError(ValueError):
    """Illegal True-I3 board operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass(frozen=True)
class TrueI3BoardSnapshot:
    """Immutable residual snapshot: board is OPEN by construction for agents."""

    residual_id: str = RESIDUAL_ID
    status: str = BOARD_STATUS
    residual_code: str = RESIDUAL_CODE
    ma_s5_process_path: str = "DONE"
    process_pass_is_board_close: bool = False
    claims_global_green: bool = False
    authority_effect: str = "None"
    related: tuple[str, ...] = (
        "EPIC-ORT-004",
        "EPIC-ORT-OEARS-MA-001",
        "sprint-ort-q006",
        "sprint-ort-oears-ma-s5",
        "PL-OE036-3",
        "PL-OE036-4",
    )
    funded_close_checklist: tuple[str, ...] = FUNDED_CLOSE_CHECKLIST
    note: str = (
        "I3 process path (classify + job bind) is available; "
        "True-I3 board stays OPEN without funded multi-host/human fireproof evidence "
        "and explicit human close. Agents refuse close."
    )
    issued_at_utc: str = ""

    def __post_init__(self) -> None:
        if self.status != "OPEN":
            raise TrueI3BoardError("agent snapshot status must be OPEN")
        if self.claims_global_green:
            raise TrueI3BoardError("must not claim GlobalGreen")
        if self.authority_effect != "None":
            raise TrueI3BoardError("authority_effect must be None")
        if self.process_pass_is_board_close:
            raise TrueI3BoardError("PASS_PROCESS must not equal board close")
        if not self.issued_at_utc:
            object.__setattr__(self, "issued_at_utc", _utc_now())

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": "omega.oears.true_i3_board_residual.v0",
            "residual_id": self.residual_id,
            "status": self.status,
            "residual_code": self.residual_code,
            "ma_s5_process_path": self.ma_s5_process_path,
            "process_pass_is_board_close": False,
            "claims_global_green": False,
            "authority_effect": "None",
            "related": list(self.related),
            "funded_close_checklist": list(self.funded_close_checklist),
            "note": self.note,
            "issued_at_utc": self.issued_at_utc,
            "nonclaims": [
                "PASS_PROCESS_is_not_board_close",
                "I3_class_is_not_GlobalGreen",
                "agent_cannot_close_True_I3_board",
                "checklist_is_not_automatic_close",
            ],
        }


def board_snapshot() -> TrueI3BoardSnapshot:
    """Return the canonical OPEN residual snapshot."""
    return TrueI3BoardSnapshot()


def refuse_agent_board_close(
    *,
    closer_id: str = "",
    evidence_refs: Optional[Sequence[str]] = None,
    claim_global_green: bool = False,
) -> None:
    """
    Hard refuse any agent/session attempt to close the True-I3 board.

    Human close is out-of-band (operator ceremony) - not this function.
    """
    if claim_global_green:
        raise TrueI3BoardError("GlobalGreen claim refused on True-I3 board")
    # Always refuse programmatic close from this host surface
    raise TrueI3BoardError(
        f"{RESIDUAL_CODE}: True-I3 board close refused for closer_id={closer_id!r}; "
        f"evidence_count={len(list(evidence_refs or []))}; "
        "human-only residual; board remains OPEN"
    )


def residual_ledger_row() -> Dict[str, Any]:
    """One residual ledger row for inventory / dashboards."""
    snap = board_snapshot().to_dict()
    return {
        "id": RESIDUAL_ID,
        "code": RESIDUAL_CODE,
        "status": "OPEN",
        "severity": "honest_residual",
        "owner": "operator",
        "blocks_claim": [
            "True-I3 board closed",
            "fireproof GlobalGreen from I3 process alone",
        ],
        "snapshot": snap,
        "authority_effect": "None",
    }


# SCALE-007 S4: human ceremony only (never default agent path)
HUMAN_CLOSE_TOKEN = "HUMAN_TRUE_I3_BOARD_CLOSE"
_AGENT_SENTINELS = frozenset(
    {
        "agent",
        "auto",
        "automatic",
        "bot",
        "system",
        "oears-host",
        "claude",
        "codex",
        "grok",
    }
)


@dataclass(frozen=True)
class TrueI3HumanCloseReceipt:
    """Receipt for funded human close ceremony (SCALE-007 S4)."""

    operator_id: str
    status: str  # CLOSED_BY_HUMAN
    evidence_refs: tuple[str, ...]
    checklist_satisfied: tuple[str, ...]
    residual_id: str = RESIDUAL_ID
    authority_effect: str = "None"
    claims_global_green: bool = False
    closed_at_utc: str = ""
    note: str = "Human-funded True-I3 board close ceremony"

    def __post_init__(self) -> None:
        if self.status != "CLOSED_BY_HUMAN":
            raise TrueI3BoardError("human close status must be CLOSED_BY_HUMAN")
        if self.claims_global_green:
            raise TrueI3BoardError("human close must not claim GlobalGreen")
        if self.authority_effect != "None":
            raise TrueI3BoardError("authority_effect must be None")
        if not self.closed_at_utc:
            object.__setattr__(self, "closed_at_utc", _utc_now())

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": "omega.oears.true_i3_human_close.v0",
            "residual_id": self.residual_id,
            "status": self.status,
            "operator_id": self.operator_id,
            "evidence_refs": list(self.evidence_refs),
            "checklist_satisfied": list(self.checklist_satisfied),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "closed_at_utc": self.closed_at_utc,
            "note": self.note,
            "law": "Human ceremony only; agents use refuse_agent_board_close",
        }


def human_close_board(
    *,
    operator_id: str,
    evidence_refs: Sequence[str],
    checklist_satisfied: Sequence[str],
    explicit_close_token: str,
    claim_global_green: bool = False,
) -> TrueI3HumanCloseReceipt:
    """
    Funded human close ceremony (SCALE-007 S4).

    Requires explicit token + full checklist + non-agent operator_id + evidence.
    Default agent path remains refuse_agent_board_close / board_snapshot OPEN.
    """
    if claim_global_green:
        raise TrueI3BoardError("GlobalGreen claim refused on True-I3 board")
    oid = (operator_id or "").strip()
    if not oid:
        raise TrueI3BoardError("operator_id required for human close")
    if oid.lower() in _AGENT_SENTINELS:
        raise TrueI3BoardError(
            f"agent/sentinel operator_id refused for True-I3 close: {operator_id!r}"
        )
    if explicit_close_token != HUMAN_CLOSE_TOKEN:
        raise TrueI3BoardError(
            "explicit_close_token must be HUMAN_TRUE_I3_BOARD_CLOSE "
            "(agents must not invent close)"
        )
    refs = tuple(r for r in evidence_refs if str(r).strip())
    if not refs:
        raise TrueI3BoardError("evidence_refs must be non-empty for human close")
    satisfied = {str(x).strip() for x in checklist_satisfied if str(x).strip()}
    missing = [c for c in FUNDED_CLOSE_CHECKLIST if c not in satisfied]
    if missing:
        raise TrueI3BoardError(
            "funded close checklist incomplete; missing: " + ", ".join(missing)
        )
    return TrueI3HumanCloseReceipt(
        operator_id=oid,
        status="CLOSED_BY_HUMAN",
        evidence_refs=refs,
        checklist_satisfied=tuple(FUNDED_CLOSE_CHECKLIST),
    )
