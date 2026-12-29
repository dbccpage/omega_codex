from __future__ import annotations
import hashlib
import json
import re
from dataclasses import dataclass
from ..domain.entities.operation_v3 import PortSpecV3
from ..domain.entities.skill_document_v3 import SkillDocumentV3
from .woland_candidate_plan import (
    _CAPABILITY_NAME,
    _MAX_INSTRUCTION_BYTES,
    _MAX_TREE_NODES,
    CandidateInstructionPlanV01,
    PlanNodeV01,
    PlanRefusal,
    _bound_port,
    compile_candidate_plan,
    port_contract,
)
from .woland_task_selection_support import (
    _DIGEST,
    _ID,
    _MAX_ROUTES,
    _canonical,
    select_candidate_plan,
    task_shape_digest,
)


@dataclass(frozen=True, slots=True)
class SelectedCandidatePlanV01:
    task_shape_digest: str
    route_id: str
    plan: CandidateInstructionPlanV01
    considered_routes: tuple[tuple[str, str, bool], ...]
    applicable_routes: tuple[tuple[str, str], ...]
    selection_digest: str
    admission: str = "Unadmitted"
