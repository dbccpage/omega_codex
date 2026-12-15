from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass
from ..domain.entities.operation_v3 import OperationV3, PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from ..domain.planar_substitution import OPERAD_COLOURS
from ..domain.value_objects.lifecycle_facets import (
    AdmissionFacet,
    DeclarationFacet,
    ExecutorBindingFacet,
    SchemaBindingFacet,
    ValidationFacet,
)
from .commands.compile_catalog import operation_content_digest
from .woland_candidate_plan_support import (
    _CAPABILITY_NAME,
    _MAX_INSTRUCTION_BYTES,
    _MAX_SOURCES,
    _MAX_TREE_DEPTH,
    _MAX_TREE_NODES,
    _PROJECTED_SOURCE,
    _PROJECTION_PATH,
    _SOURCE_NAME,
    _SOURCE_PREFIX,
    _TYPED_SOURCE_PREFIX,
    _bound_port,
    _check_operation,
    candidate_plan_material,
    compile_candidate_plan,
    port_contract,
)


@dataclass(frozen=True, slots=True)
class CandidateInstructionPlanV01:
    root_operation_id: str
    inputs: tuple[PortSpecV3, ...]
    output: PortSpecV3
    ordered_operand_bodies: tuple[str, ...]
    source_digests: tuple[tuple[str, str], ...]
    operation_ids: tuple[str, ...]
    effects: tuple[str, ...]
    tool_refs: tuple[str, ...]
    operation_count: int
    instruction_bytes: int
    plan_digest: str
    admission: str = "Unadmitted"
    canonical_payload: bytes = b""
