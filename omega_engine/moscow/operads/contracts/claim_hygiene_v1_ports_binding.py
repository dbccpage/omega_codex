from __future__ import annotations

from typing import Annotated, Literal
from pydantic import Field, TypeAdapter, model_validator
from .typed_capabilities_v1 import StrictWire, canonical_bytes
from ..domain.anti_skills.json_wire import loads_strict_json
from .claim_hygiene_v1_support import (
    COLOURS,
    EFFECTS,
    GUARD,
    LEGACY_COLOURS,
    OPERATIONS,
    _DOCS,
    parse_operation,
    validate_value,
)
from .hygiene_audit_v1 import HygieneAuditV1
from .hygiene_finding_v1 import HygieneFindingV1
from .hygiene_suggestion_v1 import HygieneSuggestionV1

PORTS = {
    "paper": TypeAdapter(Annotated[_DOCS, Field(max_length=128)]),
    "code": TypeAdapter(Annotated[_DOCS, Field(max_length=128)]),
    "hits": TypeAdapter(Annotated[list[HygieneFindingV1], Field(max_length=1024)]),
    "suggestions": TypeAdapter(Annotated[list[HygieneSuggestionV1], Field(max_length=1024)]),
    "audit": TypeAdapter(HygieneAuditV1),
}
