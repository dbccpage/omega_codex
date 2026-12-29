"""Operad Data Type: Pydantic models for multi-category operad structures and registries.

AuthorityEffect: None.

Defines the complete typed schema for coloured planar multicategories, operad
signatures, composition matrices, agent capability slices, operand registries,
evidence traces, episode sink baselines, and capability catalogs under
`.agents/skill_operads/`.
"""

from __future__ import annotations

import json
import sys
from pathlib import Path
from typing import List, Union

_REPO_ROOT = Path(__file__).resolve().parents[4]
if str(_REPO_ROOT) not in sys.path:
    sys.path.insert(0, str(_REPO_ROOT))

from omega_engine.moscow.operads.skill_operad.data_types.authority_effect import AuthorityEffect
from omega_engine.moscow.operads.skill_operad.data_types.operad_colour import OperadColour
from omega_engine.moscow.operads.skill_operad.data_types.residual_effect_kind import ResidualEffectKind
from omega_engine.moscow.operads.skill_operad.data_types.obstruction_class import ObstructionClass
from omega_engine.moscow.operads.skill_operad.data_types.meta_skill_status import MetaSkillStatus
from omega_engine.moscow.operads.skill_operad.data_types.operad_base_model import OperadBaseModel
from omega_engine.moscow.operads.skill_operad.data_types.operad_operation import OperadOperation
from omega_engine.moscow.operads.skill_operad.data_types.operad_identity_operation import OperadIdentityOperation
from omega_engine.moscow.operads.skill_operad.data_types.operad_signature import OperadSignature
from omega_engine.moscow.operads.skill_operad.data_types.composition import Composition
from omega_engine.moscow.operads.skill_operad.data_types.evidence_gate import EvidenceGate
from omega_engine.moscow.operads.skill_operad.data_types.synthesized_meta_skill import SynthesizedMetaSkill
from omega_engine.moscow.operads.skill_operad.data_types.composition_matrix import CompositionMatrix
from omega_engine.moscow.operads.skill_operad.data_types.agent_capability_slice import AgentCapabilitySlice
from omega_engine.moscow.operads.skill_operad.data_types.agent_capability_slices_manifest import AgentCapabilitySlicesManifest
from omega_engine.moscow.operads.skill_operad.data_types.obstruction_signature import ObstructionSignature
from omega_engine.moscow.operads.skill_operad.data_types.operand_provenance import OperandProvenance
from omega_engine.moscow.operads.skill_operad.data_types.operand_evidence import OperandEvidence
from omega_engine.moscow.operads.skill_operad.data_types.operand import Operand
from omega_engine.moscow.operads.skill_operad.data_types.operand_registry import OperandRegistry
from omega_engine.moscow.operads.skill_operad.data_types.evidence_trace_entry import EvidenceTraceEntry
from omega_engine.moscow.operads.skill_operad.data_types.evidence_trace_manifest import EvidenceTraceManifest
from omega_engine.moscow.operads.skill_operad.data_types.episode_sink_entry import EpisodeSinkEntry
from omega_engine.moscow.operads.skill_operad.data_types.episode_sink_baseline import EpisodeSinkBaseline
from omega_engine.moscow.operads.skill_operad.data_types.package_resource import PackageResource
from omega_engine.moscow.operads.skill_operad.data_types.executor_info import ExecutorInfo
from omega_engine.moscow.operads.skill_operad.data_types.catalog_skill import CatalogSkill
from omega_engine.moscow.operads.skill_operad.data_types.catalog_agent import CatalogAgent
from omega_engine.moscow.operads.skill_operad.data_types.capability_catalog import CapabilityCatalog

OperadOperation.model_rebuild()
OperadIdentityOperation.model_rebuild()
OperadSignature.model_rebuild()
Composition.model_rebuild()
EvidenceGate.model_rebuild()
SynthesizedMetaSkill.model_rebuild()
CompositionMatrix.model_rebuild()
AgentCapabilitySlice.model_rebuild()
AgentCapabilitySlicesManifest.model_rebuild()
ObstructionSignature.model_rebuild()
OperandProvenance.model_rebuild()
OperandEvidence.model_rebuild()
Operand.model_rebuild()
OperandRegistry.model_rebuild()
EvidenceTraceEntry.model_rebuild()
EvidenceTraceManifest.model_rebuild()
EpisodeSinkEntry.model_rebuild()
EpisodeSinkBaseline.model_rebuild()
PackageResource.model_rebuild()
ExecutorInfo.model_rebuild()
CatalogSkill.model_rebuild()
CatalogAgent.model_rebuild()
CapabilityCatalog.model_rebuild()


OperadDocument = Union[
    OperadSignature,
    CompositionMatrix,
    AgentCapabilitySlicesManifest,
    OperandRegistry,
    EpisodeSinkBaseline,
    CapabilityCatalog,
    List[EvidenceTraceEntry],
]


def load_operad_file(path: Union[str, Path]) -> OperadDocument:
    """Parse and validate any operad JSON document into its corresponding Pydantic model."""
    file_path = Path(path)
    raw = json.loads(file_path.read_text(encoding="utf-8"))

    if isinstance(raw, list):
        return [EvidenceTraceEntry.model_validate(entry) for entry in raw]

    if isinstance(raw, dict):
        if "colours" in raw and "operations" in raw:
            return OperadSignature.model_validate(raw)
        if "compositions" in raw:
            return CompositionMatrix.model_validate(raw)
        if "agents" in raw and "skills" not in raw and "catalog_digest" not in raw:
            return AgentCapabilitySlicesManifest.model_validate(raw)
        if "operands" in raw:
            return OperandRegistry.model_validate(raw)
        if "entries" in raw and ("schema" in raw or "recorded" in raw):
            return EpisodeSinkBaseline.model_validate(raw)
        if "catalog_digest" in raw or ("skills" in raw and "agents" in raw):
            return CapabilityCatalog.model_validate(raw)

    raise ValueError(f"Unable to resolve operad model type for {file_path.name}")
