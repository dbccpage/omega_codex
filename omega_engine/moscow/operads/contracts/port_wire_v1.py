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


class PortWireV1(StrictWire):
    name: Identifier
    colour: Colour
    wire_type: WireType

    @model_validator(mode="after")
    def consistent_wire_colour(self):
        expected = {
            "anti_skill_subject": "Contract",
            "anti_skill_hits": "Audit",
            "typed_audit_receipt": "Receipt",
            "code_text": "Code",
        }
        if self.colour != expected[self.wire_type]:
            raise ValueError("wire type and colour differ")
        return self
