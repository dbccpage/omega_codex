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


class PredicateAtomWireV1(StrictWire):
    operator: Literal["NOT_SUBSET_FIELDS"]
    fields: tuple[Literal["claim_scope"], Literal["evidence_scope"]]
    values: tuple[()]

    def to_domain(self) -> PredicateAtomV1:
        return PredicateAtomV1(self.operator, self.fields, self.values)

    @model_validator(mode="after")
    def existing_predicate_contract(self):
        self.to_domain()
        return self
