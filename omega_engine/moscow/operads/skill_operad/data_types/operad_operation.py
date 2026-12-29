from __future__ import annotations

import json
from datetime import datetime
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, ClassVar, Dict, List, Literal, Optional, Union

from pydantic import (
    BaseModel,
    ConfigDict,
    Field,
    StrictBool,
    StrictFloat,
    StrictInt,
    StrictStr,
    field_validator,
    model_validator,
)
from .authority_effect import AuthorityEffect
from .operad_colour import OperadColour
from .residual_effect_kind import ResidualEffectKind
from .obstruction_class import ObstructionClass
from .meta_skill_status import MetaSkillStatus
from .operad_base_model import OperadBaseModel

class OperadOperation(OperadBaseModel):
    """Multi-ary operation / morphism K : (T_1, ..., T_n) -> T_out in the multicategory."""
    skill_id: StrictStr = Field(description="Unique identifier for the skill/operation")
    name: StrictStr = Field(description="Human-readable name or identifier")
    arity: StrictInt = Field(ge=0, description="Number of source input slots")
    source_colours: List[StrictStr] = Field(description="Ordered list of input colour sorts")
    target_colour: StrictStr = Field(description="Output colour sort")
    residual_effect: Optional[StrictStr] = Field(default=None, description="Algebraic residual effect contract")
    equivariant: Optional[StrictBool] = Field(default=None, description="Whether symmetric Sn action is admitted")
    agent_scope: Optional[List[StrictStr]] = Field(default=None, description="Agents permitted to execute this operation")
    description: Optional[StrictStr] = Field(default=None, description="Description of the operation semantics")
    source_digest: Optional[StrictStr] = Field(default=None, description="SHA256 digest of source definition")
    source_path: Optional[StrictStr] = Field(default=None, description="Path to canonical source implementation")

    @field_validator("source_colours")
    @classmethod
    def validate_arity_matches_sources(cls, v: List[str], info: Any) -> List[str]:
        # Arity must match length of source_colours when both present
        arity = info.data.get("arity")
        if arity is not None and len(v) != arity:
            raise ValueError(f"source_colours length ({len(v)}) must match arity ({arity})")
        return v

