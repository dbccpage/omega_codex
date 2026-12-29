from __future__ import annotations

"""Typed domain models for Workflows, Agents, Skills, and Anti-Skill references.

All types are immutable, strongly typed, and enforce AuthorityEffect: None.
"""
import hashlib
import json
import re
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import PurePosixPath
from types import MappingProxyType
from typing import Any
from omega_engine.moscow.operads.domain.value_objects.authority import AuthorityEffect
from .models_support import NAME_PATTERN
from .models_support import DIGEST_PATTERN
from .models_support import ADMITTED_COLOURS
from .models_support import ADMITTED_RESIDUAL
from .models_support import DECLARATION_STRICT_EXPLICIT
from .models_support import DECLARATION_COMPATIBILITY_DEFAULTED
from .models_support import DECLARATION_STATUSES
from .models_support import normalize_estate_path
from .models_support import _validate_name
from .models_support import _validate_digest
from .models_support import _validate_authority_none
from .instruction_atom_v1 import InstructionAtomV1
from .skill_operation_v1 import SkillOperationV1
from .skill_family_v1 import SkillFamilyV1
from .residual_claim_ref_v1 import ResidualClaimRefV1
from .skill_spec_v1 import SkillSpecV1
from .meta_skill_spec_v1 import MetaSkillSpecV1
from .agent_skill_binding_v1 import AgentSkillBindingV1
from .agent_spec_v1 import AgentSpecV1
from .models_skill_def_v1_binding import SkillDefV1
from .models_agent_def_v1_binding import AgentDefV1
from .workflow_node_v1 import WorkflowNodeV1
from .models_workflow_node_def_v1_binding import WorkflowNodeDefV1
from .workflow_edge_v1 import WorkflowEdgeV1
from .workflow_spec_v1 import WorkflowSpecV1
from .models_workflow_def_v1_binding import WorkflowDefV1
from .catalog_anti_skill_ref_v1 import CatalogAntiSkillRefV1
from .source_parity_receipt_v1 import SourceParityReceiptV1
from .legacy_estate_snapshot_v1 import LegacyEstateSnapshotV1
from .estate_diagnostic_finding_v1 import EstateDiagnosticFindingV1
from .estate_diagnostics_v1 import EstateDiagnosticsV1
from .estate_catalog_snapshot_v1 import EstateCatalogSnapshotV1
