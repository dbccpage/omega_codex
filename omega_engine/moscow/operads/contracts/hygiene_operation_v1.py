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


class HygieneOperationV1(StrictWire):
    schema_version: Literal["oeop.claim-hygiene-operation.v1"]
    operation_id: str
    inputs: tuple[str, ...]
    output: str
    instruction: Annotated[str, Field(min_length=1, max_length=4096)]
    guards: tuple[str, ...] = ()

    @model_validator(mode="after")
    def declared_signature(self):
        expected = OPERATIONS.get(self.operation_id)
        if expected is None or (self.inputs, self.output) != expected[:2]:
            raise ValueError("HYGIENE_SIGNATURE_MISMATCH")
        if self.guards != ((GUARD,) if self.operation_id == "glossa.scan_hype_prose" else ()):
            raise ValueError("HYGIENE_GUARD_MISMATCH")
        return self
