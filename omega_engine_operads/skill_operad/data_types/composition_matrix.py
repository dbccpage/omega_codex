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
from .synthesized_meta_skill import SynthesizedMetaSkill

class CompositionMatrix(OperadBaseModel):
    """Multi-ary composition table, synthesized meta-skills, and associativity rules."""
    compositions: List[Composition] = Field(description="Admitted partial composition pairs")
    synthesized_meta_skills: List[SynthesizedMetaSkill] = Field(
        default_factory=list,
        description="Higher-order synthesized composite operations"
    )
    associativity_laws: List[Dict[str, Any]] = Field(
        default_factory=list,
        description="Certified operadic associativity equations"
    )
    composites: List[Dict[str, Any]] = Field(
        default_factory=list,
        description="Pre-computed composite operation terms"
    )

