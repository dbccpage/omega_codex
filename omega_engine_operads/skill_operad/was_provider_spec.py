from __future__ import annotations

from typing import List, Literal, Optional
from pydantic import BaseModel, ConfigDict, Field, model_validator
from .wasdto import WASDTO


class WASProviderSpec(WASDTO):
    id: str
    automatic_agent_root: Optional[str] = None
    automatic_skill_root: Optional[str] = None
    automatic_rule_root: Optional[str] = None
    automatic_workflow_root: Optional[str] = None
    configuration_is_enforcement: bool = False
    mutation_projection: str = "admitted-read-only"
