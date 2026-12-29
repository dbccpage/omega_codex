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
from .operad_operation import OperadOperation
from .operad_identity_operation import OperadIdentityOperation
from .operad_signature import OperadSignature
from .composition import Composition
from .evidence_gate import EvidenceGate

class SynthesizedMetaSkill(OperadBaseModel):
    """Synthesized composite operation produced by operadic contraction."""
    id: StrictStr = Field(description="Synthesized skill identifier")
    name: StrictStr = Field(description="Human-readable synthesized skill name")
    source_colours: List[StrictStr] = Field(description="Input colours")
    target_colour: StrictStr = Field(description="Output colour")
    description: Optional[StrictStr] = Field(default=None, description="Functional summary")
    status: Optional[StrictStr] = Field(default="provisional", description="Promotion status")
    evidence_gate: Optional[EvidenceGate] = Field(default=None, description="Promotion requirements")

