"""Software run-plan domain model. AuthorityEffect: None."""

from __future__ import annotations

from dataclasses import dataclass, field
from datetime import datetime, timezone
from typing import Any, Dict, List

from omega_engine_woland.domain.research.paper_run_graph import AUTHORITY_EFFECT

SCHEMA_VERSION = "omega.oears.code_plan.v1"
SPRINT = "sprint_ort_oears_scale_006_s1"
PROGRAM_SOFTWARE = "software"


class CodePlanError(ValueError):
    """Illegal software plan operation."""


def _utc_now() -> str:
    return datetime.now(timezone.utc).isoformat()


@dataclass
class CodeRunPlan:
    target_path: str
    target_hash: str
    program_id: str
    required_stage_ids: List[str]
    skipped_stage_ids: List[str]
    stage_catalog: List[Dict[str, Any]]
    notes: List[str] = field(default_factory=list)
    authority_effect: str = AUTHORITY_EFFECT
    claims_global_green: bool = False
    schema_version: str = SCHEMA_VERSION
    sprint: str = SPRINT
    created_at_utc: str = field(default_factory=_utc_now)

    def __post_init__(self) -> None:
        if self.authority_effect != AUTHORITY_EFFECT:
            raise CodePlanError("authority_effect must be None")
        if self.claims_global_green:
            raise CodePlanError("must not claim GlobalGreen")

    def to_dict(self) -> Dict[str, Any]:
        return {
            "schema_version": self.schema_version,
            "sprint": self.sprint,
            "target_path": self.target_path,
            "target_hash": self.target_hash,
            "program_id": self.program_id,
            "required_stage_ids": list(self.required_stage_ids),
            "skipped_stage_ids": list(self.skipped_stage_ids),
            "stage_catalog": list(self.stage_catalog),
            "notes": list(self.notes),
            "authority_effect": self.authority_effect,
            "claims_global_green": self.claims_global_green,
            "created_at_utc": self.created_at_utc,
            "law": (
                "CODE plan is read-only ODASDS twin; no auto-apply; "
                "no paper stage_5; AuthorityEffect None"
            ),
        }
