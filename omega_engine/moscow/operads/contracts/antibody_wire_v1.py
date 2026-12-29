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
from .digested_guidance_wire_v1 import DigestedGuidanceWireV1
from .repository_resource_wire_v1 import RepositoryResourceWireV1


class AntibodyWireV1(DigestedGuidanceWireV1):
    kind: Literal["antibody"]
    antibody_id: Annotated[str, Field(pattern="^[a-z][a-z0-9_-]{0,127}$")]
    pharmacy_status: Literal["candidate"]
    prompt: RepositoryResourceWireV1
    prompt_uri: Text
    signal1_epitope: Text
    signal2_required_danger: Text
    harmful_example: Text
    benign_example: Text

    @model_validator(mode="after")
    def existing_prompt_address(self):
        from ..domain.prompt_hierarchy.models import PromptUri

        PromptUri.parse(self.prompt_uri)
        return self
