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
from .composition_matrix import CompositionMatrix
from .agent_capability_slice import AgentCapabilitySlice
from .agent_capability_slices_manifest import AgentCapabilitySlicesManifest
from .obstruction_signature import ObstructionSignature
from .operand_provenance import OperandProvenance
from .operand_evidence import OperandEvidence
from .operand import Operand
from .operand_registry import OperandRegistry
from .evidence_trace_entry import EvidenceTraceEntry
from .evidence_trace_manifest import EvidenceTraceManifest

class EpisodeSinkEntry(OperadBaseModel):
    """Historical baseline entry for an execution episode."""
    day: StrictStr = Field(description="Filename of the day log")
    id: StrictStr = Field(description="UUID of the episode")
    missing: List[StrictStr] = Field(default_factory=list, description="Missing required fields in historical log")
    unknown: List[StrictStr] = Field(default_factory=list, description="Unrecognized fields")
    misfiled_day: StrictBool = Field(default=False, description="Whether timestamp date deviated from filename date")

