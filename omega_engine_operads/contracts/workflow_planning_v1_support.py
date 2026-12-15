from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field
from .typed_capabilities_v1 import Colour, StrictWire, canonical_bytes
from .typed_workflow_v1 import Digest
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.entities.operation_v3 import PortSpecV3
from ..domain.value_objects.content_digest import ContentDigest
from ..domain.value_objects.identifier import ColourId, SchemaRef
from ..domain.value_objects.planning import PlanSearchRequestV1


def parse_planning_request(raw):
    from .workflow_planning_request_v1 import WorkflowPlanningRequestV1

    if type(raw) is not bytes or not 1 <= len(raw) <= 131072:
        raise ValueError("PLAN_REQUEST_SIZE_INVALID")
    return WorkflowPlanningRequestV1.model_validate_json(
        canonical_bytes(loads_strict_json(raw.decode("utf8")))
    ).to_domain()
