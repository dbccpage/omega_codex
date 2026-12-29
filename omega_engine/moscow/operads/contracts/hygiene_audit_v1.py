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
from .hygiene_suggestion_v1 import HygieneSuggestionV1


class HygieneAuditV1(StrictWire):
    status: Literal["COMPLIANT", "LINT_DIFF_PRODUCED"]
    suggestions: Annotated[list[HygieneSuggestionV1], Field(max_length=1024)]
    authority_effect: Literal["None"] = "None"
    scope: Literal["lexical findings, not truth verification"] = (
        "lexical findings, not truth verification"
    )

    @model_validator(mode="after")
    def disposition(self):
        if (self.status == "COMPLIANT") != (not self.suggestions):
            raise ValueError("AUDIT_DISPOSITION_MISMATCH")
        return self
