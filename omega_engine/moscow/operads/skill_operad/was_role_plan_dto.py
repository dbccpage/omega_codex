from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO
from .was_role_profile import WASRoleProfile


class WASRolePlanDTO(WASDTO):
    model_config = ConfigDict(extra="ignore", populate_by_name=True)
    schema_uri: str = Field(alias="schema", default="anomalon.agent-system.a01.role-plan.v1")
    proposal_only: Optional[bool] = None
    admitted: Optional[bool] = None
    active_profiles: List[WASRoleProfile] = Field(default_factory=list)
    planned_profiles: List[WASRoleProfile] = Field(default_factory=list)
    residual: Optional[str] = "Admitted: WAS V1 Role Plan DTO Schema"

    @model_validator(mode="after")
    def active_profile_ids_are_unique(self) -> "WASRolePlanDTO":
        ids = [profile.id for profile in self.active_profiles]
        if len(ids) != len(set(ids)):
            raise ValueError("active profile IDs must be unique")
        return self
