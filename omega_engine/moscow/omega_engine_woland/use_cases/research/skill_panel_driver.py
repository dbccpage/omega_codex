"""Bounded skill-panel execution for one OEARS rip-papers stage (S1: improver only).

Wires:
- stage_routes.improver_default_route / run_propose_for_route (SCALE-001)
- Optional StageDriver stages.ndjson tape
- Fixture gateway by default

Does **not** rewrite paper bodies, auto-apply proposals, invoke stage_5,
mint AuthorityEffect, or claim GlobalGreen.
"""

from __future__ import annotations

import hashlib
import json
import uuid
from dataclasses import dataclass, field
from datetime import datetime, timezone
from pathlib import Path
from typing import Any, Dict, List, Optional

from omega_engine_woland.domain.providers.types import CandidateRequest
from omega_engine_woland.domain.research.protocols import (
    ClaimQueueError,
    ClaimQueuePort,
    ProposalGatewayPort,
    StageRoutePort,
    get_claim_queue_port,
    get_stage_route_port,
)
from omega_engine_woland.use_cases.research.stage5_on_demand import (
    RESIDUAL_STAGE5_SKIPPED,
    Stage5OnDemandError,
    evaluate_stage5_on_demand,
    skip_stage5_on_demand,
)
from omega_engine_woland.use_cases.research.stage_driver import (
    StageDriver,
    StageDriverError,
    StageReceipt,
    get_stage,
)

AUTHORITY_EFFECT = "None"
SCHEMA_VERSION = "omega.oears.skill_panel_receipt.v1"
SPRINT = "sprint_ort_oears_scale_002_s1"
BOUNDED_SPOE_ID = "rip-papers"
BOUNDED_STAGE_ID = "stage_1_improver"
RESIDUAL_CLAIM_QUEUE_EMPTY = "OEARS-SCALE-002-CLAIM-QUEUE-EMPTY"
# back-compat alias (S1 residual id string)
RESIDUAL_STAGE5_SKIPPED_LEGACY = "OEARS-SCALE-002-STAGE5-ON-DEMAND-SKIP"

RESIDUAL_HUMAN_APPLY = "OEARS-SCALE-002-HUMAN-APPLY"
RESIDUAL_NO_AUTO_PROMOTE = "OEARS-SCALE-002-NO-AUTO-PROMOTE"
# RESIDUAL_STAGE5_SKIPPED imported from stage5_on_demand


class SkillPanelError(ValueError):
    """Illegal skill-panel driver operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


def _failed_propose_note(exc: BaseException) -> str:
    """Keep a charged PFP refusal on the FAILED tape, including its raw reply."""
    note = f"panel propose failed: {type(exc).__name__}"
    checked = getattr(exc, "checked", None)
    if not isinstance(checked, dict):
        return note
    budget = getattr(exc, "budget_receipt", None)
    if hasattr(budget, "to_dict"):
        budget = budget.to_dict()
    try:
        detail = json.dumps({
            "code": getattr(exc, "code", type(exc).__name__),
            "pfp": checked,
            "budget_receipt": budget,
        }, sort_keys=True, ensure_ascii=True)
    except (TypeError, ValueError):
        return note
    return note + " " + detail


def _tree_fingerprint(paper_path: Path) -> str:
    """Lightweight content fingerprint (not full tree walk)."""
    h = hashlib.sha256()
    h.update(str(paper_path.resolve()).encode("utf-8"))
    if paper_path.is_file():
        h.update(paper_path.read_bytes())
    elif paper_path.is_dir():
        for p in sorted(paper_path.rglob("*")):
            if p.is_file() and p.suffix.lower() in {
                ".md",
                ".yaml",
                ".yml",
                ".json",
                ".toml",
            }:
                rel = p.relative_to(paper_path).as_posix().encode("utf-8")
                h.update(rel)
                h.update(p.read_bytes()[:65536])
    return h.hexdigest()


@dataclass
class SkillPanelReceipt:
    """Residual-honest receipt for one skill-panel stage run."""

    receipt_id: str
    job_id: str
    stage_id: str
    skill_id: str
    spoe_id: str
    paper_path: str
    residual_id: str
    status: str  # STARTED | COMPLETED | FAILED | REFUSED
    stage_route: Dict[str, Any] = field(default_factory=dict)
    propose_receipt: Dict[str, Any] = field(default_factory=dict)
    residual_open_ids: List[str] = field(default_factory=list)
    claim_queue_receipt: Dict[str, Any] = field(default_factory=dict)
    one_row_selected: bool = False
    human_apply_required: bool = True
    applied: bool = False
    stage_5_invoked: bool = False
    stage_5_gate: Dict[str, Any] = field(default_factory=dict)
    note: str = ""
    tree_sha256: str = ""
    created_at_utc: str = ""
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise SkillPanelError("authority_effect must be None")
        if self.claims_global_green:
            raise SkillPanelError("skill panel must not claim GlobalGreen")
        if self.applied:
            raise SkillPanelError(
                "skill panel receipt must not set applied=True "
                "(human apply is host-owned; this driver never applies)"
            )
        if self.stage_5_invoked:
            raise SkillPanelError("skill panel must not invoke stage_5 (on-demand law)")
        if self.status == "COMPLETED" and not self.human_apply_required:
            raise SkillPanelError(
                "COMPLETED skill-panel runs must keep human_apply_required=True"
            )
        if not self.stage_5_gate:
            self.stage_5_gate = skip_stage5_on_demand().to_dict()
        if not self.created_at_utc:
            self.created_at_utc = _utc_now()

    def to_dict(self) -> Dict[str, Any]:
        gate = dict(self.stage_5_gate)
        return {
            "schema_version": self.schema_version,
            "receipt_id": self.receipt_id,
            "job_id": self.job_id,
            "stage_id": self.stage_id,
            "skill_id": self.skill_id,
            "spoe_id": self.spoe_id,
            "paper_path": self.paper_path,
            "residual_id": self.residual_id,
            "status": self.status,
            "stage_route": dict(self.stage_route),
            "propose_receipt": dict(self.propose_receipt),
            "residual_open_ids": list(self.residual_open_ids),
            "claim_queue_receipt": dict(self.claim_queue_receipt),
            "one_row_selected": self.one_row_selected,
            "human_apply_required": self.human_apply_required,
            "applied": self.applied,
            "stage_5_invoked": self.stage_5_invoked,
            "stage_5": gate.get("stage_5") or gate.get("status") or "skipped_on_demand",
            "stage_5_gate": gate,
            "note": self.note,
            "tree_sha256": self.tree_sha256,
            "created_at_utc": self.created_at_utc,
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "sprint": self.sprint,
        }


class SkillPanelDriver:
    """Run one bounded panel stage against a frozen paper path."""

    def __init__(
        self,
        *,
        gateway: ProposalGatewayPort,
        job_id: Optional[str] = None,
        tape_dir: Optional[Path | str] = None,
        route_resolver: Optional[StageRoutePort] = None,
        claim_queue_adapter: Optional[ClaimQueuePort] = None,
    ) -> None:
        self.gateway = gateway
        self.job_id = (job_id or str(uuid.uuid4())).strip()
        self.stage_driver: Optional[StageDriver] = None
        if tape_dir is not None:
            self.stage_driver = StageDriver(tape_dir)
        self.route_resolver = route_resolver
        self.claim_queue_adapter = claim_queue_adapter

    def _require_improver_stage(self, stage_id: str) -> Any:
        sid = stage_id.strip()
        if sid != BOUNDED_STAGE_ID:
            raise SkillPanelError(
                f"SCALE-002 S1 binds only {BOUNDED_STAGE_ID!r}; got {sid!r}"
            )
        resolver = self.route_resolver or get_stage_route_port()
        route = resolver.resolve_stage_route(stage_id=sid)
        if route.skill_id != "paper-improver":
            raise SkillPanelError(f"expected paper-improver, got {route.skill_id}")
        return route

    def run_improver_panel(
        self,
        paper_path: Path | str,
        *,
        residual_id: str = "R-PANEL-001",
        system: str = "OEARS panel improver (residual-honest; no GlobalGreen)",
        user: Optional[str] = None,
        require_local_live: bool = False,
        request_stage_5: bool = False,
        stage_5_on_demand_token: Optional[str] = None,
    ) -> SkillPanelReceipt:
        """Execute stage_1_improver propose against a paper path (fixture OK).

        stage_5 defaults to skipped_on_demand (SCALE-002 S4).
        """
        path = Path(paper_path)
        if not path.exists():
            raise SkillPanelError(f"paper_path does not exist: {path}")

        try:
            stage5_gate = evaluate_stage5_on_demand(
                request_stage_5=request_stage_5,
                on_demand_token=stage_5_on_demand_token,
            )
        except Stage5OnDemandError as exc:
            raise SkillPanelError(f"stage_5 gate: {exc}") from exc

        route = self._require_improver_stage(BOUNDED_STAGE_ID)
        spec = get_stage(BOUNDED_STAGE_ID)
        fp = _tree_fingerprint(path)
        text = user or (
            f"Paper residual {residual_id} at {path.name}: "
            "propose residual-honest improver notes only; "
            "do not claim proof or GlobalGreen; do not apply package diffs."
        )

        residuals = [
            residual_id,
            RESIDUAL_HUMAN_APPLY,
            RESIDUAL_NO_AUTO_PROMOTE,
            stage5_gate.residual_id,
        ]

        # Optional STARTED tape
        if self.stage_driver is not None:
            started = StageReceipt.issue(
                job_id=self.job_id,
                stage_id=spec.stage_id,
                status="STARTED",
                result_token="panel_improver_started",
                residual_open_ids=residuals,
                note="skill_panel_driver improver begin",
                tree_sha256=fp,
            )
            self.stage_driver.append_receipt(started)

        resolver = self.route_resolver or get_stage_route_port()
        try:
            _cand, propose_receipt = resolver.run_propose_for_route(
                self.gateway,
                route,
                CandidateRequest(system=system, user=text),
                require_local_live=require_local_live,
            )
        except Exception as exc:  # noqa: BLE001 — surface as panel FAILED
            if self.stage_driver is not None:
                failed = StageReceipt.issue(
                    job_id=self.job_id,
                    stage_id=spec.stage_id,
                    status="FAILED",
                    result_token="panel_improver_failed",
                    residual_open_ids=residuals,
                    note=_failed_propose_note(exc),
                    tree_sha256=fp,
                )
                try:
                    self.stage_driver.append_receipt(failed)
                except StageDriverError:
                    pass
            raise SkillPanelError(f"improver panel propose failed: {exc}") from exc

        if self.stage_driver is not None:
            completed = StageReceipt.issue(
                job_id=self.job_id,
                stage_id=spec.stage_id,
                status="COMPLETED",
                result_token="panel_improver_proposed_not_applied",
                residual_open_ids=residuals,
                note="skill_panel_driver improver propose complete; not applied",
                tree_sha256=fp,
                claims_pass=False,
            )
            self.stage_driver.append_receipt(completed)

        return SkillPanelReceipt(
            receipt_id=str(uuid.uuid4()),
            job_id=self.job_id,
            stage_id=spec.stage_id,
            skill_id=spec.skill_id,
            spoe_id=BOUNDED_SPOE_ID,
            paper_path=str(path.resolve()),
            residual_id=residual_id,
            status="COMPLETED",
            stage_route=route.to_receipt(),
            propose_receipt=propose_receipt,
            residual_open_ids=residuals,
            human_apply_required=True,
            applied=False,
            stage_5_invoked=False,
            stage_5_gate=stage5_gate.to_dict(),
            note=(
                "Panel propose only; human ACCEPT required for apply; "
                f"stage_5={stage5_gate.status}."
            ),
            tree_sha256=fp,
        )

    def run_improver_panel_from_claim_queue(
        self,
        paper_path: Path | str,
        *,
        system: str = "OEARS panel improver (residual-honest; no GlobalGreen)",
        user: Optional[str] = None,
        require_local_live: bool = False,
        priority_asc: bool = True,
        prefer_scale: bool = False,
        request_stage_5: bool = False,
        stage_5_on_demand_token: Optional[str] = None,
    ) -> SkillPanelReceipt:
        """Select **one** open claim-queue row, then run improver panel on it.

        SCALE-002 S2 law: one residual per round. Does not close the row
        (human/host owns queue mutation after ACCEPT).
        prefer_scale=True selects docs/scale_claim_queue.yaml first (S3).
        """
        path = Path(paper_path)
        if not path.exists():
            raise SkillPanelError(f"paper_path does not exist: {path}")

        cq = self.claim_queue_adapter or get_claim_queue_port()
        try:
            queue, selected = cq.select_one_open_from_paper(
                path, priority_asc=priority_asc, prefer_scale=prefer_scale
            )
        except ClaimQueueError as exc:
            raise SkillPanelError(f"claim queue: {exc}") from exc

        cq_receipt = queue.to_receipt(selected)
        if selected is None:
            fp = _tree_fingerprint(path)
            gate = skip_stage5_on_demand().to_dict()
            return SkillPanelReceipt(
                receipt_id=str(uuid.uuid4()),
                job_id=self.job_id,
                stage_id=BOUNDED_STAGE_ID,
                skill_id="paper-improver",
                spoe_id=BOUNDED_SPOE_ID,
                paper_path=str(path.resolve()),
                residual_id=RESIDUAL_CLAIM_QUEUE_EMPTY,
                status="REFUSED",
                stage_route={},
                propose_receipt={},
                residual_open_ids=[
                    RESIDUAL_CLAIM_QUEUE_EMPTY,
                    RESIDUAL_HUMAN_APPLY,
                    RESIDUAL_NO_AUTO_PROMOTE,
                    RESIDUAL_STAGE5_SKIPPED,
                ],
                claim_queue_receipt=cq_receipt,
                one_row_selected=False,
                human_apply_required=True,
                applied=False,
                stage_5_invoked=False,
                stage_5_gate=gate,
                note="claim queue empty — no open residual; refuse panel round",
                tree_sha256=fp,
            )

        panel = self.run_improver_panel(
            path,
            residual_id=selected.id,
            system=system,
            user=user,
            require_local_live=require_local_live,
            request_stage_5=request_stage_5,
            stage_5_on_demand_token=stage_5_on_demand_token,
        )
        panel.claim_queue_receipt = cq_receipt
        panel.one_row_selected = True
        panel.note = (
            f"One-row claim-queue select id={selected.id!r} "
            f"priority={selected.priority}; " + panel.note
        )
        return panel


def run_fixture_improver_panel(
    paper_path: Path | str,
    *,
    gateway: ProposalGatewayPort,
    residual_id: str = "R-PANEL-001",
    job_id: Optional[str] = None,
    tape_dir: Optional[Path | str] = None,
) -> Dict[str, Any]:
    """Convenience: fixture gateway improver panel → receipt dict."""
    driver = SkillPanelDriver(gateway=gateway, job_id=job_id, tape_dir=tape_dir)
    return driver.run_improver_panel(paper_path, residual_id=residual_id).to_dict()


def run_fixture_improver_panel_from_claim_queue(
    paper_path: Path | str,
    *,
    gateway: ProposalGatewayPort,
    job_id: Optional[str] = None,
    tape_dir: Optional[Path | str] = None,
) -> Dict[str, Any]:
    """Convenience: one-row claim-queue select → fixture improver panel."""
    driver = SkillPanelDriver(gateway=gateway, job_id=job_id, tape_dir=tape_dir)
    return driver.run_improver_panel_from_claim_queue(paper_path).to_dict()
