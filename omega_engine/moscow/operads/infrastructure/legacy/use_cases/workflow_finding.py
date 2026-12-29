from __future__ import annotations

import json
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from omega_engine.moscow.operads.domain.capability_catalog_v1 import decode_capability_catalog
from ..catalog_v2 import NodeAssignmentV1
from ..models import AgentSpecV1, WorkflowSpecV1


@dataclass(frozen=True)
class WorkflowFinding:
    workflow_id: str
    finding_kind: str
    operation: str
    message: str
