from __future__ import annotations

import hashlib
import json
from typing import Annotated, Literal, Union
from pydantic import BaseModel, ConfigDict, Field, TypeAdapter, model_validator
from ..domain.anti_skills.anti_skill_v2 import PredicateAtomV1, PredicateExpressionV1
from ..domain.anti_skills.json_wire import loads_strict_json
from ..domain.capability_catalog_v1 import ResourceRefV1
from .typed_capabilities_v1_support import (
    Colour,
    Identifier,
    PROFILE,
    ROOT,
    SCHEMA,
    Text,
    WireType,
    canonical_bytes,
    contract_json_schema,
    digest_bytes,
    parse_typed_capability,
)
from .strict_wire import StrictWire


class RepositoryResourceWireV1(StrictWire):
    path: str
    sha256: Annotated[str, Field(pattern="^[0-9a-f]{64}$")]
    byte_length: Annotated[int, Field(ge=1, le=131072)]

    def to_domain(self) -> ResourceRefV1:
        return ResourceRefV1(self.path, self.sha256, self.byte_length)

    @model_validator(mode="after")
    def confined_resource(self):
        self.to_domain()
        return self
