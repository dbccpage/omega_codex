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
from .workflow_planning_v1_support import parse_planning_request


class PlanningPortV1(StrictWire):
    name: Annotated[str, Field(min_length=1, max_length=512)]
    colour_id: Colour
    schema_ref: Annotated[str, Field(min_length=1, max_length=512)]
    schema_digest: Digest
    validator_ref: Annotated[str, Field(min_length=1, max_length=512)]
    validator_digest: Digest

    def to_domain(self):
        return PortSpecV3(
            self.name,
            ColourId(self.colour_id),
            SchemaRef(self.schema_ref),
            ContentDigest.sha256(self.schema_digest[7:]),
            self.validator_ref,
            ContentDigest.sha256(self.validator_digest[7:]),
        )
