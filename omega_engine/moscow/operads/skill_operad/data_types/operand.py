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

class Operand(OperadBaseModel):
    """Atomic prompt instruction or repair strategy operand pluggable into agent context."""
    operand_id: StrictStr = Field(description="Unique operand identifier (e.g. op_exact_cochain_coboundary_repair)")
    title: StrictStr = Field(description="Human-readable title")
    description: StrictStr = Field(description="Summary of operand effect")
    text: StrictStr = Field(description="Executable prompt instruction text")
    prompt_injection_text: Optional[StrictStr] = Field(default=None, description="Full injection text template")
    source_colour: Optional[StrictStr] = Field(default=None, description="Input sort")
    source_colours: Optional[List[StrictStr]] = Field(default=None, description="Input sorts list")
    target_colour: Optional[StrictStr] = Field(default=None, description="Output sort")
    obstruction_class: Optional[StrictStr] = Field(default=None, description="Class of obstruction addressed")
    obstruction_signature: Optional[Union[ObstructionSignature, Dict[str, Any]]] = None
    ddc_motif: Optional[StrictStr] = Field(default=None, description="DDC trace motif (e.g. CR, RR)")
    content_bytes_len: Optional[StrictInt] = Field(default=None, description="Byte length of payload")
    token_estimate: Optional[StrictInt] = Field(default=None, description="Token estimate for context budget")
    preconditions: Optional[List[StrictStr]] = Field(default=None, description="Preconditions required for application")
    provenance: Optional[Union[OperandProvenance, Dict[str, Any]]] = None
    evidence: Optional[Union[OperandEvidence, Dict[str, Any]]] = None
    status: Optional[StrictStr] = Field(default=None, description="Promotion status")
    half_life_runs: Optional[StrictInt] = Field(default=None, description="Remaining decay half-life in runs")
    replay_evidence_hash: Optional[StrictStr] = Field(default=None, description="SHA256 of replay verification receipt")
    authority_effect: Optional[StrictStr] = Field(default="None", description="AuthorityEffect marker; must be None")

