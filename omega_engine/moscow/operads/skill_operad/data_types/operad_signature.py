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

class OperadSignature(OperadBaseModel):
    """Full signature of the coloured operad: colour dictionary, identities, and operations."""
    colours: Dict[StrictStr, StrictStr] = Field(
        description="Map of admitted colour sort names to their structural definitions"
    )
    identities: List[OperadOperation] = Field(
        default_factory=list,
        description="Identity operations for each colour sort"
    )
    operations: List[OperadOperation] = Field(
        description="All multi-ary operations admitted to the operad"
    )

