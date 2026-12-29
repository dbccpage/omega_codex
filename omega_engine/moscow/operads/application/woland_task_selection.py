from __future__ import annotations

"Deterministic, non-authorizing task-to-candidate-plan selection for Woland.\n\nThe caller supplies an exact task shape and an explicit bounded route set. No\nobjective-text inference, model tie-break, source-declared admission, or live\ndispatch occurs here. AuthorityEffect: None.\n"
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
from .woland_task_selection_support import _ID
from .woland_task_selection_support import _DIGEST
from .woland_task_selection_support import _MAX_ROUTES
from .woland_task_selection_support import _canonical
from .woland_task_shape_v01 import WolandTaskShapeV01
from .woland_candidate_route_v01 import WolandCandidateRouteV01
from .selected_candidate_plan_v01 import SelectedCandidatePlanV01
from .woland_task_selection_support import task_shape_digest
from .woland_task_selection_support import select_candidate_plan
from .woland_task_selection_support import _EXPORTS as __all__
