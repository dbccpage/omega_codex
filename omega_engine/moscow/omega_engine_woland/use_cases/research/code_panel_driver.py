"""Bounded skill-panel for one CODE stage (default: rust principal propose).
Optional soviet inspect receipt (host judge slot — no LLM).

AuthorityEffect: None. No auto-apply. No GlobalGreen.
"""

from __future__ import annotations

import hashlib
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

from omega_engine_woland.domain.providers.types import CandidateRequest
from omega_engine_woland.domain.research.protocols import (
    ProposalGatewayPort,
    StageRoutePort,
    get_stage_route_port,
)
from omega_engine_woland.domain.research.stage_spec import (
    CODE_PANEL_DEFAULT_STAGE_ID,
    CODE_STAGE_PIPELINE,
)
from omega_engine_woland.use_cases.research.stage_driver import get_code_stage

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.code_panel_receipt.v1"
SPRINT = "sprint_ort_oears_scale_006_s2"
BOUNDED_SPOE_ID = "rip-code"
BOUNDED_STAGE_ID = CODE_PANEL_DEFAULT_STAGE_ID

RESIDUAL_HUMAN_APPLY = "OEARS-SCALE-006-HUMAN-APPLY"
RESIDUAL_NO_AUTO_PROMOTE = "OEARS-SCALE-006-NO-AUTO-PROMOTE"
RESIDUAL_SOVIET_REQUIRED = "OEARS-SCALE-006-SOVIET-INSPECT-REQUIRED"


class CodePanelError(ValueError):
    """Illegal code panel driver operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _target_fingerprint(target: Path) -> str:
    h = hashlib.sha256()
    h.update(str(target.resolve()).encode("utf-8"))
    if target.is_file():
        h.update(target.read_bytes()[:65536])
    return h.hexdigest()


@dataclass
class CodePanelReceipt:
    receipt_id: str
    target_path: str
    stage_id: str
    skill_id: str
    status: str
    applied: bool = False
    stage_route: dict[str, Any] | None = None
    propose_receipt: dict[str, Any] | None = None
    soviet_route: dict[str, Any] | None = None
    soviet_status: str = "SKIPPED"
    residual_open_ids: list[str] = field(default_factory=list)
    notes: list[str] = field(default_factory=list)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise CodePanelError("authority_effect must be None")
        if self.claims_global_green:
            raise CodePanelError("must not claim GlobalGreen")
        if self.applied:
            raise CodePanelError("code panel must not set applied=True")

    def to_dict(self) -> dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "receipt_id": self.receipt_id,
            "target_path": self.target_path,
            "stage_id": self.stage_id,
            "skill_id": self.skill_id,
            "status": self.status,
            "applied": self.applied,
            "stage_route": self.stage_route,
            "propose_receipt": self.propose_receipt,
            "soviet_route": self.soviet_route,
            "soviet_status": self.soviet_status,
            "residual_open_ids": list(self.residual_open_ids),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "created_at_utc": self.created_at_utc,
            "spoe_id": BOUNDED_SPOE_ID,
            "law": (
                "CODE panel: proposal only; applied=False; soviet is host judge; "
                "human ACCEPT for apply; AuthorityEffect None"
            ),
        }


@dataclass
class CodePanelDriver:
    """CODE proposal panel with an injected gateway and advisory host-judge slot.

    The caller owns gateway/transport composition. This interface is not a
    runtime admission check, and recording the host slot does not run a judge.
    """

    gateway: ProposalGatewayPort
    run_soviet: bool = True
    route_resolver: StageRoutePort | None = None

    def run_default(
        self,
        target_path: Path | str,
        *,
        stage_id: str = BOUNDED_STAGE_ID,
        prompt: str = "",
    ) -> CodePanelReceipt:
        target = Path(target_path)
        if not target.exists():
            raise CodePanelError(f"target does not exist: {target}")

        stage = get_code_stage(stage_id)
        if stage_id != BOUNDED_STAGE_ID and stage_id not in {
            s.stage_id for s in CODE_STAGE_PIPELINE
        }:
            raise CodePanelError(f"unsupported code panel stage {stage_id!r}")

        resolver = self.route_resolver or get_stage_route_port()
        route = (
            resolver.code_rust_propose_default_route()
            if stage_id == BOUNDED_STAGE_ID
            else resolver.resolve_stage_route(stage_id=stage_id)
        )
        if route.tier.value != "propose_cheap" and stage_id == BOUNDED_STAGE_ID:
            raise CodePanelError("panel-default code stage must be propose_cheap")

        fp = _target_fingerprint(target)
        body = prompt or (
            f"CODE propose for target={target.resolve()} fingerprint={fp[:16]} "
            f"stage={stage_id} skill={stage.skill_id}"
        )
        req = CandidateRequest(
            system="oears code panel (SCALE-006); proposal only",
            user=body,
        )
        cand, prop_meta = resolver.run_propose_for_route(self.gateway, route, req)

        residuals = [
            RESIDUAL_HUMAN_APPLY,
            RESIDUAL_NO_AUTO_PROMOTE,
            RESIDUAL_SOVIET_REQUIRED,
        ]
        notes = [
            "caller-composed proposal gateway",
            f"candidate_model={cand.model}",
            "applied=False always",
        ]

        soviet_route_dict: dict[str, Any] | None = None
        soviet_status = "SKIPPED"
        if self.run_soviet:
            sroute = resolver.code_soviet_inspect_route()
            soviet_route_dict = sroute.to_receipt()
            # Host judge: no LLM — record REQUIRED residual honesty
            soviet_status = "HOST_JUDGE_RECORDED"
            notes.append("soviet inspector = host judge slot (no LLM promote)")

        content = cand.content if hasattr(cand, "content") else str(cand)
        return CodePanelReceipt(
            receipt_id=str(uuid.uuid4()),
            target_path=str(target.resolve()),
            stage_id=stage.stage_id,
            skill_id=stage.skill_id,
            status="COMPLETED",
            applied=False,
            stage_route=route.to_receipt(),
            propose_receipt={
                **prop_meta,
                "candidate_text_sha256": hashlib.sha256(
                    content.encode("utf-8")
                ).hexdigest(),
            },
            soviet_route=soviet_route_dict,
            soviet_status=soviet_status,
            residual_open_ids=residuals,
            notes=notes,
        )


def run_fixture_code_rust_panel(
    target_path: Path | str,
    *,
    gateway: ProposalGatewayPort,
    route_resolver: StageRoutePort | None = None,
) -> CodePanelReceipt:
    """Run the CODE panel with an explicitly composed proposal gateway.

    The caller selects fixture transport; this helper constructs no gateway.
    The soviet host-judge slot is recorded only, not independently executed.
    """
    return CodePanelDriver(
        gateway=gateway, run_soviet=True, route_resolver=route_resolver
    ).run_default(target_path)
