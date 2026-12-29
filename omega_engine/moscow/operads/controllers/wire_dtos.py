from __future__ import annotations

"""Pydantic wire models for FastAPI serialization and HTTP contracts."""
from pydantic import BaseModel, Field, field_validator
from omega_engine_governance.domain.ingress.limits import (
    MAX_ADMITTED_TEXT_BYTES,
    REFUSAL_TEXT_TOO_LARGE,
    check_text_bytes,
)
from .compile_catalog_request import CompileCatalogRequest
from .verify_catalog_request import VerifyCatalogRequest
from .compile_projection_request import CompileProjectionRequest
from .compile_licensed_term_request import CompileLicensedTermRequest
from .workflow_node_wire import WorkflowNodeWire
from .workflow_edge_wire import WorkflowEdgeWire
from .validate_workflows_request import ValidateWorkflowsRequest
