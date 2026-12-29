from __future__ import annotations

"""OperationV3 Entity in OEWAS V3."""
from dataclasses import dataclass
from typing import Tuple
from ..value_objects.authority import AUTHORITY_RANK, AuthorityEffect
from ..value_objects.content_digest import ContentDigest
from ..value_objects.identifier import ColourId, OperandId, OperationId, SchemaRef
from ..value_objects.lifecycle_facets import SkillLifecycleV3
from .operation_v3_operation_v3 import (
    OperationDefinition,
    OperationV3,
    PortSpecV3,
)

__all__ = [
    "OperationDefinition",
    "OperationV3",
    "PortSpecV3",
]
