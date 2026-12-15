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
from .predicate_atom_wire_v1 import PredicateAtomWireV1
from .strict_wire import StrictWire


class PredicateWireV1(StrictWire):
    mode: Literal["ALL"]
    atoms: tuple[PredicateAtomWireV1]

    def to_domain(self) -> PredicateExpressionV1:
        return PredicateExpressionV1(self.mode, tuple((atom.to_domain() for atom in self.atoms)))
