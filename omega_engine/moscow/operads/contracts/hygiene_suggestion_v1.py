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
from .hygiene_finding_v1 import HygieneFindingV1


class HygieneSuggestionV1(StrictWire):
    finding: HygieneFindingV1
    suggestion: Annotated[str, Field(min_length=1, max_length=2048)]
    applied: Literal[False] = False
