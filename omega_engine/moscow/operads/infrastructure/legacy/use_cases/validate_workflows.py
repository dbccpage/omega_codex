from __future__ import annotations

"""Validates workflow definitions against operad signatures and agent licenses."""
import json
from collections.abc import Mapping
from dataclasses import dataclass
from pathlib import Path
from omega_engine.moscow.operads.domain.capability_catalog_v1 import decode_capability_catalog
from ..catalog_v2 import NodeAssignmentV1
from ..models import AgentSpecV1, WorkflowSpecV1
from .workflow_finding import WorkflowFinding
from .workflow_validation_report import WorkflowValidationReport
from .validate_workflows_use_case import ValidateWorkflowsUseCase
