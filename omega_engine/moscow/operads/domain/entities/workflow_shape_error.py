from __future__ import annotations
from omega_engine.moscow.operads.domain.domain_error import DomainError
import re
from dataclasses import dataclass, fields
from ..value_objects.identifier import OperationId
from .typed_workflow_support import _DIGEST, _ID, _collection, _identifier, _slot


class WorkflowShapeError(DomainError, ValueError):
    """A malformed finite graph declaration at the domain seam."""

    code = "WORKFLOW_SHAPE_INVALID"
