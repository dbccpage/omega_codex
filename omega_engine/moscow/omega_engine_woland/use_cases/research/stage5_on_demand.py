"""stage_5 (paper-build / public object) on-demand gate for panel automation.

Default policy: **skip** — receipt status `skipped_on_demand`.
Automation never auto-invokes stage_5. Explicit on-demand request is recorded
only; actual paper-build remains a separate host/operator action.

AuthorityEffect: None. Not promotion.
"""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, Optional

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.stage5_on_demand_receipt.v1"
SPRINT = "sprint_ort_oears_scale_002_s4"

STAGE_5_ID = "stage_5_build_public_object"
STAGE_5_SKILL = "paper-build"

# Canonical status tokens (epic exit string)
STATUS_SKIPPED_ON_DEMAND = "skipped_on_demand"
STATUS_REQUESTED_ON_DEMAND = "requested_on_demand"
STATUS_REFUSED_NOT_ON_DEMAND = "refused_not_on_demand"

# Explicit operator token required to request stage_5 (still does not run build)
ON_DEMAND_TOKEN = "ON_DEMAND_STAGE_5"

RESIDUAL_STAGE5_SKIPPED = "OEARS-SCALE-002-STAGE5-ON-DEMAND-SKIP"
RESIDUAL_STAGE5_REQUESTED = "OEARS-SCALE-002-STAGE5-ON-DEMAND-REQUESTED"


class Stage5OnDemandError(ValueError):
    """Illegal stage_5 on-demand gate operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass(frozen=True)
class Stage5GateReceipt:
    """Receipt for stage_5 automation gate evaluation."""

    status: str  # skipped_on_demand | requested_on_demand | refused_not_on_demand
    stage_id: str = STAGE_5_ID
    skill_id: str = STAGE_5_SKILL
    invoked: bool = False
    on_demand: bool = True
    default_skip: bool = True
    residual_id: str = RESIDUAL_STAGE5_SKIPPED
    note: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise Stage5OnDemandError("authority_effect must be None")
        if self.claims_global_green:
            raise Stage5OnDemandError("stage_5 gate must not claim GlobalGreen")
        if self.invoked:
            raise Stage5OnDemandError(
                "stage_5 gate must not set invoked=True "
                "(automation never runs paper-build; on-demand is request-only)"
            )
        if self.status not in {
            STATUS_SKIPPED_ON_DEMAND,
            STATUS_REQUESTED_ON_DEMAND,
            STATUS_REFUSED_NOT_ON_DEMAND,
        }:
            raise Stage5OnDemandError(f"bad stage_5 status {self.status!r}")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "stage_5": self.status,  # epic-facing shorthand
            "status": self.status,
            "stage_id": self.stage_id,
            "skill_id": self.skill_id,
            "invoked": self.invoked,
            "on_demand": self.on_demand,
            "default_skip": self.default_skip,
            "residual_id": self.residual_id,
            "note": self.note,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "sprint": self.sprint,
            "created_at_utc": self.created_at_utc,
        }


def skip_stage5_on_demand(
    *,
    note: str = "",
) -> Stage5GateReceipt:
    """Default automation path: stage_5 skipped (on-demand only)."""
    return Stage5GateReceipt(
        status=STATUS_SKIPPED_ON_DEMAND,
        invoked=False,
        on_demand=True,
        default_skip=True,
        residual_id=RESIDUAL_STAGE5_SKIPPED,
        note=note
        or (
            "stage_5 skipped_on_demand: automation default; "
            "paper-build requires explicit operator on-demand request"
        ),
    )


def evaluate_stage5_on_demand(
    *,
    request_stage_5: bool = False,
    on_demand_token: Optional[str] = None,
    allow_auto_invoke: bool = False,
) -> Stage5GateReceipt:
    """Evaluate stage_5 policy for panel automation.

    - Default (request_stage_5=False): skipped_on_demand
    - request without valid token: raises (hard refuse)
    - request with ON_DEMAND_STAGE_5 token: requested_on_demand (still not invoked)
    - allow_auto_invoke=True: always refused (automation must never auto-invoke)
    """
    if allow_auto_invoke:
        raise Stage5OnDemandError(
            "stage_5 auto-invoke refused: on-demand law "
            f"(use request_stage_5 + token {ON_DEMAND_TOKEN!r}; "
            "host runs paper-build separately)"
        )

    if not request_stage_5:
        return skip_stage5_on_demand()

    token = (on_demand_token or "").strip()
    if token != ON_DEMAND_TOKEN:
        raise Stage5OnDemandError(
            f"stage_5 refused_not_on_demand: missing or bad on_demand_token "
            f"(expected {ON_DEMAND_TOKEN!r})"
        )

    return Stage5GateReceipt(
        status=STATUS_REQUESTED_ON_DEMAND,
        invoked=False,
        on_demand=True,
        default_skip=False,
        residual_id=RESIDUAL_STAGE5_REQUESTED,
        note=(
            "stage_5 requested_on_demand: operator token accepted; "
            "automation did not invoke paper-build (host SPOE separate)"
        ),
    )


def refuse_if_stage5_auto(
    *,
    stage_5_invoked: bool = False,
    status: Optional[str] = None,
) -> None:
    """Hard refuse if a receipt claims stage_5 was auto-invoked."""
    if stage_5_invoked:
        raise Stage5OnDemandError(
            "stage_5 auto-invoke forbidden in SCALE-002 panel automation"
        )
    if status and status not in {
        STATUS_SKIPPED_ON_DEMAND,
        STATUS_REQUESTED_ON_DEMAND,
        STATUS_REFUSED_NOT_ON_DEMAND,
        None,
        "",
    }:
        # unknown ok only if not claiming invoke
        pass
