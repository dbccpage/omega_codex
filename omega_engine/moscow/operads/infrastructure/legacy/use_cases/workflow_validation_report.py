from __future__ import annotations

import json
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from omega_engine.moscow.operads.domain.capability_catalog_v1 import decode_capability_catalog
from ..catalog_v2 import NodeAssignmentV1
from ..models import AgentSpecV1, WorkflowSpecV1
from .workflow_finding import WorkflowFinding


@dataclass(frozen=True)
class WorkflowValidationReport:
    total_workflows: int
    valid_workflows: int
    findings: tuple[WorkflowFinding, ...]
    unlicensed_workflow_nodes: tuple[dict[str, object], ...] = ()
    authority_effect: str = "None"
