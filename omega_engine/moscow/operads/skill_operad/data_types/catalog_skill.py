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
from .episode_sink_entry import EpisodeSinkEntry
from .episode_sink_baseline import EpisodeSinkBaseline
from .package_resource import PackageResource
from .executor_info import ExecutorInfo

class CatalogSkill(OperadBaseModel):
    """Fully resolved skill record in the capability catalog."""
    skill_id: StrictStr
    name: StrictStr
    description: StrictStr
    arity: StrictInt = Field(ge=0)
    source_colours: List[StrictStr]
    target_colour: StrictStr
    families: List[StrictStr] = Field(default_factory=list)
    invocation: StrictStr = Field(default="discipline")
    invocation_explicit: StrictBool = Field(default=False)
    entrypoint_state: StrictStr = Field(default="TRACKED_CANONICAL")
    authority_effect: StrictStr = Field(default="none")
    residual_effect: Optional[StrictStr] = None
    equivariant: Optional[StrictBool] = None
    agent_scope: Optional[List[StrictStr]] = Field(default_factory=list)
    declared_dependencies: Optional[List[StrictStr]] = Field(default_factory=list)
    declared_triggers: Optional[List[StrictStr]] = Field(default_factory=list)
    source_path: Optional[StrictStr] = None
    source_digest: Optional[StrictStr] = None
    package_resources: Optional[List[PackageResource]] = Field(default_factory=list)
    executor: Optional[Union[ExecutorInfo, Dict[str, Any]]] = None

