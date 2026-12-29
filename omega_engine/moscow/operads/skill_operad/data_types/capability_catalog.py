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
from .catalog_skill import CatalogSkill
from .catalog_agent import CatalogAgent

class CapabilityCatalog(OperadBaseModel):
    """Complete sealed capability catalog of the agent/skill operad estate."""
    schema_version: StrictStr = Field(description="Schema version string")
    authority_effect: StrictStr = Field(default="none")
    inventory_kind: StrictStr = Field(default="canonical_git_estate")
    catalog_digest: StrictStr = Field(description="SHA256 seal digest over the catalog")
    skills: List[CatalogSkill] = Field(description="All compiled skills")
    agents: List[CatalogAgent] = Field(description="All compiled agents")

