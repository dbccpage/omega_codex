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
from .repository_resource_wire_v1 import RepositoryResourceWireV1
from .strict_wire import StrictWire


class DigestedLessonWireV1(StrictWire):
    """Existing lesson concepts, with an exact source resource instead of a loose path."""

    source: RepositoryResourceWireV1
    source_revision: Text
    evidence_excerpt: Text
    failed_claim: Text
    counterexample: Text
    cause: Text
    correction: Text
    verification: Text
    applicability: Text
    exceptions: Text
